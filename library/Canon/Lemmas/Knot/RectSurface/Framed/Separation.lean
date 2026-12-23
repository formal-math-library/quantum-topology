/-
Curves near levelled rectilinear curves.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.Crossings
import Canon.Lemmas.Knot.RectSurface.Framed.Angle

/-!
# Curves near levelled rectilinear curves

Closed curves whose points over a vertical interval stay near its line, with monotone progress,
and whose points over a horizontal interval stay on its line, with monotone progress, meet at
vertices only as long as the horizontal ones lie below the plane and the vertical ones above it or
away from all horizontal lines (`loop_eq_of_levels`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {r : ℕ → Rail} {k : ℕ}

/-- The parameter `θ` of the circle `k` is that of one of its vertices. -/
def IsVertexTime (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (θ : ℝ) : Prop :=
  (k + 1 < 2 * g ∧ loop g a k θ = loop g a k π) ∨
    ∃ j, j + 1 = k ∧ loop g a k θ = loop g a j π

/-- The vertices lie in the windows. -/
theorem IsVertexTime.inWindow {θ : ℝ} (hv : IsVertexTime g a k θ) (hk : k < 2 * g) (hδ : 0 ≤ δ) :
    InWindow g a δ k θ := by
  have e : ∀ j, (loopX a j π).re = a (j + 1) := fun j => by
    rw [loopX_ofReal, Real.cos_pi, ofReal_re, mid, rad]
    ring
  rcases hv with ⟨h1, h2⟩ | ⟨j, rfl, h2⟩
  · refine Or.inl ⟨h1, ?_⟩
    rw [show loopX a k θ = loopX a k π from congrArg Prod.fst h2, e, sub_self, abs_zero]
    exact hδ
  · refine Or.inr ⟨j, rfl, hk, ?_⟩
    rw [show loopX a (j + 1) θ = loopX a j π from congrArg Prod.fst h2, e, sub_self, abs_zero]
    exact hδ

/-- A vector crossing the line of another one is independent of it. -/
theorem injective_of_coord {v x : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} (hv : v ≠ 0)
    (h0 : v i = 0) (hx : x i ≠ 0) : Injective (tangentMap v x) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h1 : z.re * v i + z.im * x i = 0 := by
    simpa [tangentMap_apply] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y i) hz
  have him : z.im = 0 := by simpa [h0, hx] using h1
  rw [tangentMap_apply, him, zero_smul, add_zero, smul_eq_zero] at hz
  exact Complex.ext (hz.resolve_right hv) him

/-- A time of a vertical interval is inside it or in a horizontal interval. -/
theorem mem_horI_or_mem_Ioo (hs : StrictMono (r k).τ) {q : ℤ} {θ : ℝ} (h : θ ∈ (r k).vertI q) :
    (∃ q', θ ∈ (r k).horI q') ∨ θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)) := by
  rcases eq_or_lt_of_le h.1 with e | h1
  · refine Or.inl ⟨q - 1, ?_⟩
    rw [← e, Rail.horI, show 2 * (q - 1) + 2 = 2 * q by ring]
    exact right_mem_Icc.2 (hs.monotone (by omega))
  rcases eq_or_lt_of_le h.2 with e | h2
  · refine Or.inl ⟨q, ?_⟩
    rw [e, Rail.horI]
    exact left_mem_Icc.2 (hs.monotone (by omega))
  · exact Or.inr ⟨h1, h2⟩

/-- **Curves near levelled rectilinear curves meet at the vertices only.** -/
theorem loop_eq_of_levels {c c₁ : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)} {η : ℝ}
    (hrail : ∀ k < 2 * g, (r k).IsRailOf (c k))
    (hX : ∀ k < 2 * g, ∀ j < 2 * g, ∀ i i', |(r k).X i - (r j).X i'| ≤ 2 * η →
      k = j ∧ ((r k).m : ℤ) ∣ i - i')
    (hY : ∀ k < 2 * g, ∀ j < 2 * g, ∀ i i', (r k).Y i = (r j).Y i' →
      k = j ∧ ((r k).m : ℤ) ∣ i - i')
    (hp : ∀ k, Periodic (c₁ k) (2 * π))
    (hx : ∀ k < 2 * g, ∀ i, ∀ θ ∈ (r k).vertI i, |c₁ k θ 0 - (r k).X i| ≤ η)
    (hy : ∀ k < 2 * g, ∀ i,
      StrictMonoOn (fun θ => ((r k).Y i - (r k).Y (i - 1)) * c₁ k θ 1) ((r k).vertI i))
    (hy' : ∀ k < 2 * g, ∀ i, ∀ θ ∈ (r k).horI i, c₁ k θ 1 = (r k).Y i)
    (hx' : ∀ k < 2 * g, ∀ i,
      StrictMonoOn (fun θ => ((r k).X (i + 1) - (r k).X i) * c₁ k θ 0) ((r k).horI i))
    (hV : ∀ k < 2 * g, ∀ i, ∀ θ ∈ Ioo ((r k).τ (2 * i)) ((r k).τ (2 * i + 1)),
      (∀ j < 2 * g, ∀ i', c₁ k θ 1 ≠ (r j).Y i') ∨
        0 ≤ c₁ k θ 2 ∧ (c₁ k θ 2 = 0 → IsVertexTime g a k θ))
    (hH : ∀ k < 2 * g, ∀ i, ∀ θ ∈ Ioo ((r k).τ (2 * i + 1)) ((r k).τ (2 * i + 2)),
      c₁ k θ 2 ≤ 0 ∧ (c₁ k θ 2 = 0 → IsVertexTime g a k θ))
    (hinj : ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, IsVertexTime g a k θ → IsVertexTime g a j φ →
      c₁ k θ = c₁ j φ → loop g a k θ = loop g a j φ)
    {k j : ℕ} (hk : k < 2 * g) (hj : j < 2 * g) {θ φ : ℝ} (he : c₁ k θ = c₁ j φ) :
    loop g a k θ = loop g a j φ := by
  have hper : ∀ (l : ℕ) (x : ℝ) (n : ℤ), c₁ l (x + n * (2 * π)) = c₁ l x := fun l x n => by
    simpa using (hp l).int_mul n x
  have key : ∀ {k j : ℕ}, k < 2 * g → j < 2 * g → ∀ {θ φ : ℝ} {q q' : ℤ}, θ ∈ (r k).vertI q →
      φ ∈ (r j).vertI q' → c₁ k θ = c₁ j φ → loop g a k θ = loop g a j φ := by
    intro k j hk hj θ φ q q' hθ hφ he
    have h1 := hx k hk q θ hθ
    have h2 := hx j hj q' φ hφ
    rw [he, abs_le] at h1
    rw [abs_le] at h2
    obtain ⟨rfl, n, hn⟩ := hX k hk j hj q q'
      (abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩)
    have hφ' := (hrail k hk).vertI_shift hφ n
    rw [show q' + n * ((r k).m : ℤ) = q by linarith] at hφ'
    rw [(hy k hk q).injOn hθ hφ' (by simp only [he, hper]), loop_add_int]
  have key' : ∀ {k j : ℕ}, k < 2 * g → j < 2 * g → ∀ {θ φ : ℝ} {q q' : ℤ}, θ ∈ (r k).horI q →
      φ ∈ (r j).horI q' → c₁ k θ = c₁ j φ → loop g a k θ = loop g a j φ := by
    intro k j hk hj θ φ q q' hθ hφ he
    obtain ⟨rfl, n, hn⟩ := hY k hk j hj q q' (by rw [← hy' k hk q θ hθ, he, hy' j hj q' φ hφ])
    have hφ' := (hrail k hk).horI_shift hφ n
    rw [show q' + n * ((r k).m : ℤ) = q by linarith] at hφ'
    rw [(hx' k hk q).injOn hθ hφ' (by simp only [he, hper]), loop_add_int]
  have cross : ∀ {k j : ℕ}, k < 2 * g → j < 2 * g → ∀ {θ φ : ℝ} {q q' : ℤ}, θ ∈ (r k).horI q →
      φ ∈ (r j).vertI q' → c₁ k θ = c₁ j φ → loop g a k θ = loop g a j φ := by
    intro k j hk hj θ φ q q' hθ hφ he
    rcases Rail.mem_vertI_or_mem_Ioo (hrail k hk).strictMono hθ with ⟨q₁, h₁⟩ | h₁
    · exact key hk hj h₁ hφ he
    rcases mem_horI_or_mem_Ioo (hrail j hj).strictMono hφ with ⟨q₂, h₂⟩ | h₂
    · exact key' hk hj hθ h₂ he
    obtain ⟨hz, hvθ⟩ := hH k hk q θ h₁
    rcases hV j hj q' φ h₂ with hne | ⟨hz', hvφ⟩
    · exact absurd (by rw [← he, hy' k hk q θ hθ]) (hne k hk q)
    · have e2 : c₁ k θ 2 = c₁ j φ 2 := by rw [he]
      exact hinj k hk j hj θ φ (hvθ (by linarith)) (hvφ (by linarith)) he
  obtain ⟨q, hq | hq⟩ := (hrail k hk).exists_mem θ <;>
    obtain ⟨q', hq' | hq'⟩ := (hrail j hj).exists_mem φ
  · exact key hk hj hq hq' he
  · exact (cross hj hk hq' hq he.symm).symm
  · exact cross hk hj hq hq' he
  · exact key' hk hj hq hq' he

/-- Finitely many real numbers, repeated periodically, have gaps. -/
theorem exists_line_gap (L : ℕ → ℤ → ℝ) (m : ℕ → ℕ) (hm : ∀ k < 2 * g, 0 < m k)
    (hp : ∀ k < 2 * g, ∀ i, L k (i + m k) = L k i) :
    ∃ η > 0, ∀ k < 2 * g, ∀ j < 2 * g, ∀ i i', |L k i - L j i'| < η → L k i = L j i' := by
  classical
  set S := (Finset.range (2 * g)).biUnion fun k => (Finset.Ico (0 : ℤ) (m k)).image (L k)
  have hS : ∀ k < 2 * g, ∀ i, L k i ∈ S := fun k hk i => by
    have hper : Periodic (L k) (m k : ℤ) := hp k hk
    obtain ⟨j, hj, e⟩ := hper.exists_mem_Ico₀ (by exact_mod_cast hm k hk) i
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk,
      Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj.1, hj.2⟩, e.symm⟩⟩
  set T := insert 1 (((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => |p.1 - p.2|)
  refine ⟨T.min' (Finset.insert_nonempty _ _), ?_, fun k hk j hj i i' h => ?_⟩
  · refine (Finset.lt_min'_iff _ _).2 fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)
  · by_contra hne
    refine absurd h (not_lt.2 (Finset.min'_le _ _ ?_))
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(L k i, L j i'),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hS k hk i, hS j hj i'⟩, hne⟩, rfl⟩)

end Knot.SpineModel.Framing

end
