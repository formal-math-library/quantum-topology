/-
Pieces of foam between rows of bricks are realised in all surroundings.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.SandwichMatrix
import Canon.Lemmas.FloerLinks.TangleMaps.Surroundings
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LadderDiscs

/-!
# Pieces in all surroundings

What a foam between two webs is in a disc round some rows is realised, up to collars, by a foam
between the same rows in any other surroundings. This is so in particular for two ladders.

* `FoamCat.Sl2.IsStraight.exists_inner`: in the disc a web goes on.
* `FoamCat.Sl2.AgreeOutside.thickness_eq`: webs that are the same outside are as thick there.
* `FoamCat.Sl2.exists_realisations`: the piece that is realised everywhere.
* `FoamCat.Sl2.IsSurrounding.exists_realisations`: the same between ladders.
-/

open GlFoam GlFoam.Brick GlFoam.FoamBetween FloerLinks FloerLinks.OneLine
open FloerLinks.TangleMaps Set

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m L a N : ℕ} {ℓ : Labels m} {p q : Rows m} {U : Set (ℝ × ℝ)} {H₀ H : ℤ × ℤ →₀ ℤ}

/-- A segment of the grid with a point in the disc and an end off it is an upright that ends at this
point. -/
theorem IsStraight.exists_upright (hU : IsLadderDisc m L a U) (h : IsStraight m L a H) {s : Segment}
    (hs : jump H s ≠ 0) (he : ¬ (point (start s) ∈ U ∧ point (finish s) ∈ U)) {z : ℝ × ℝ}
    (hz : z ∈ U) (hzs : z ∈ segment ℝ (point (start s)) (point (finish s))) :
    ∃ i t : ℤ, start s = (i, t) ∧ finish s = (i, t + 1) ∧ (1 ≤ i ∧ i ≤ m) ∧
      (z = point (i, t + 1) ∧ point (i, t) ∉ U ∨ z = point (i, t) ∧ point (i, t + 1) ∉ U) := by
  obtain ⟨⟨b₁, b₂⟩, b₃, b₄⟩ := mem_segment_bounds hzs
  obtain ⟨c₁, c₂, c₃, c₄⟩ := hU.subset z.1 z.2 hz
  have up : ∀ i t : ℤ, start s = (i, t) → finish s = (i, t + 1) →
      ∃ i t : ℤ, start s = (i, t) ∧ finish s = (i, t + 1) ∧ (1 ≤ i ∧ i ≤ m) ∧
        (z = point (i, t + 1) ∧ point (i, t) ∉ U ∨ z = point (i, t) ∧ point (i, t + 1) ∉ U) := by
    intro i t h₀ h₁
    rw [h₀, h₁] at he
    simp only [h₀, h₁] at b₁ b₂ b₃ b₄
    push_cast at b₄
    have hi : z.1 = i := le_antisymm b₂ b₁
    rw [hi] at c₁ c₂
    have hi₁ : 1 ≤ i ∧ i ≤ m := by
      have c₁' : 0 < i := by exact_mod_cast c₁
      have c₂' : i < m + 1 := by exact_mod_cast c₂
      omega
    refine ⟨i, t, h₀, h₁, hi₁, ?_⟩
    obtain ⟨y, y', hy⟩ := hU.upright i hi₁.1 hi₁.2
    have hy' : ∀ k : ℤ, point (i, k) ∈ U ↔ y ≤ k ∧ k ≤ y' := fun k =>
      (hy k).trans (and_congr Int.cast_le Int.cast_le)
    have hz' := (hy z.2).1 (hi ▸ hz)
    have d₁ : y ≤ t + 1 := by exact_mod_cast hz'.1.trans b₄
    have d₂ : t ≤ y' := by exact_mod_cast b₃.trans hz'.2
    rw [hy', hy'] at he ⊢
    rcases lt_or_ge t y with hty | hty
    · obtain rfl : y = t + 1 := by omega
      exact Or.inl ⟨Prod.ext hi (le_antisymm (by simpa [point] using b₄) hz'.1), by omega⟩
    · obtain rfl : y' = t := by omega
      exact Or.inr ⟨Prod.ext hi (le_antisymm hz'.2 b₃), by omega⟩
  obtain ⟨⟨i, j⟩, k⟩ := s
  match k, hs, he, up, b₁, b₂, b₃, b₄ with
  | 0, hs, he, up, b₁, b₂, b₃, b₄ =>
    exfalso
    simp only [start, finish] at b₁ b₂ b₃ b₄
    push_cast at b₁ b₂ b₃ b₄
    rcases h.cases hs with h' | h' | h' | h' | h'
    · exact he ⟨hU.point_mem (by omega) (by omega) (by omega) (by omega),
        hU.point_mem (by omega) (by omega) (by omega) (by omega)⟩
    · have : (i : ℝ) + 1 ≤ 0 := by exact_mod_cast h'
      linarith
    · have : (m : ℝ) + 1 ≤ i := by exact_mod_cast h'
      linarith
    · have : (j : ℝ) ≤ -a := by exact_mod_cast h'
      linarith
    · have : (L : ℝ) + a + 1 ≤ j := by exact_mod_cast h'
      linarith
  | 1, _, _, up, _, _, _, _ => exact up i (i + 2 * j - 1) rfl (by simp [finish])
  | 2, _, _, up, _, _, _, _ => exact up i (i + 2 * j) rfl rfl

/-- **In the disc the web goes on**: its points there are on segments in the disc. -/
theorem IsStraight.exists_inner (hU : IsLadderDisc m L a U) (h : IsStraight m L a H) {z : ℝ × ℝ}
    (hz : z ∈ U) (hw : z ∈ webSupport (web H)) : ∃ e : Fin (web H).numEdges,
      (web H).tail e ∈ U ∧ (web H).head e ∈ U ∧
        z ∈ segment ℝ ((web H).tail e) ((web H).head e) := by
  classical
  by_contra! hno
  obtain ⟨e, he⟩ := mem_iUnion.1 hw
  have key : ∀ e : Fin (web H).numEdges, z ∈ segment ℝ ((web H).tail e) ((web H).head e) →
      ∃ i t : ℤ, (1 ≤ i ∧ i ≤ m) ∧
        s((web H).tail e, (web H).head e) = s(point (i, t), point (i, t + 1)) ∧
        (z = point (i, t + 1) ∧ point (i, t) ∉ U ∨ z = point (i, t) ∧ point (i, t + 1) ∉ U) := by
    intro e he
    have hin := fun q : (web H).tail e ∈ U ∧ (web H).head e ∈ U => hno e q.1 q.2 he
    rw [tail_head_mem] at hin
    rcases tail_head_eq H e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at he ⊢
    · obtain ⟨i, t, q₁, q₂, hi, hzt⟩ := h.exists_upright hU (jump_segmentOf_ne H e) hin hz he
      exact ⟨i, t, hi, by rw [q₁, q₂], hzt⟩
    · rw [segment_symm] at he
      obtain ⟨i, t, q₁, q₂, hi, hzt⟩ := h.exists_upright hU (jump_segmentOf_ne H e) hin hz he
      exact ⟨i, t, hi, by rw [q₁, q₂, Sym2.eq_swap], hzt⟩
  obtain ⟨i, t, hi, hends, hzt⟩ := key e he
  have hend : (web H).tail e = z ∨ (web H).head e = z := by
    rcases hzt with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases Sym2.eq_iff.1 hends with ⟨q, q'⟩ | ⟨q, q'⟩ <;>
      simp [q, q']
  -- another segment at the point goes on in the disc
  have hdeg := (web H).degree z (hend.imp (fun q => ⟨e, q⟩) fun q => ⟨e, q⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  obtain ⟨e₁, he₁, hne⟩ := Finset.exists_mem_ne (s := (web H).segmentsThrough z)
    (by rcases hdeg with q | q <;> exact lt_of_lt_of_eq (by norm_num) q.symm) e
  obtain ⟨i', t', -, hends', hzt'⟩ := key e₁ ((PlaneWeb.mem_segmentsThrough.1 he₁).elim
    (fun q => q ▸ left_mem_segment ℝ _ _) fun q => q ▸ right_mem_segment ℝ _ _)
  obtain ⟨y, y', hy⟩ := hU.upright i hi.1 hi.2
  have hy' : ∀ k : ℤ, point (i, k) ∈ U ↔ y ≤ k ∧ k ≤ y' := fun k =>
    (hy k).trans (and_congr Int.cast_le Int.cast_le)
  have r₁ := (hy' (i - 1)).1 (hU.point_mem hi.1 hi.2 (by omega) (by omega))
  have r₂ := (hy' i).1 (hU.point_mem hi.1 hi.2 (by omega) (by omega))
  have same : ∀ {c c' : ℤ × ℤ}, z = point c → z = point c' → c = c' := fun q q' =>
    point_injective (q.symm.trans q')
  have eq : (i', t') = (i, t) → False := fun q => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
    exact hne ((web H).eq_of_ends (hends'.trans hends.symm))
  rcases hzt with ⟨q, o⟩ | ⟨q, o⟩ <;> rcases hzt' with ⟨q', o'⟩ | ⟨q', o'⟩ <;>
    obtain ⟨rfl, hk⟩ := Prod.mk.inj (same q' q)
  · exact eq (Prod.ext rfl (by simpa using hk))
  · subst hk
    rw [q, hy'] at hz
    rw [hy'] at o o'
    omega
  · subst hk
    rw [q, hy'] at hz
    rw [hy'] at o o'
    omega
  · exact eq (Prod.ext rfl hk)

/-- Webs that are the same outside the ladder are as thick there. -/
theorem AgreeOutside.thickness_eq (hU : IsLadderDisc m L a U) (h : AgreeOutside m L H₀ H)
    {e : Fin (web H₀).numEdges} {e' : Fin (web H).numEdges}
    (he : (web H₀).tail e ∉ U ∨ (web H₀).head e ∉ U) (ht : (web H).tail e' = (web H₀).tail e)
    (hh : (web H).head e' = (web H₀).head e) :
    (web H).thickness e' = (web H₀).thickness e := by
  obtain ⟨e₁, -, h₁, h₂, h₃⟩ := exists_segment_eq (G := H) (e := e)
    (h.jump_eq hU (not_and_or.1 fun hs => not_and_or.2 he (tail_head_mem.2 hs)))
  obtain rfl : e' = e₁ := (web H).eq_of_ends (by rw [ht, hh, h₁, h₂])
  exact h₃

/-- **A piece is realised whatever lies outside.**  There is one piece that is realised in all
surroundings of the same rows, and where the given piece is realised, it is by a foam with the same
colour matrix. -/
theorem exists_realisations (hU : IsLadderDisc m L a U) (K₀ K : ℤ × ℤ →₀ ℤ) (P : LocalTerm N) :
    ∃ S : LocalTerm N, ∀ (H₀ H : ℤ × ℤ →₀ ℤ) (W : FoamBetween (web H₀) (web H)),
      SameRows m L a K₀ H₀ → SameRows m L a K H → AgreeOutside m L H₀ H → P.IsRealizedBy U W →
        (∃ W' : FoamBetween (web H₀) (web H), S.IsRealizedBy U W' ∧
          colourMatrix N W' = colourMatrix N W) ∧
        ∀ G₀ G : ℤ × ℤ →₀ ℤ, SameRows m L a K₀ G₀ → SameRows m L a K G → AgreeOutside m L G₀ G →
          ∃ V : FoamBetween (web G₀) (web G), S.IsRealizedBy U V := by
  by_cases hex : ∃ (H₀ H : ℤ × ℤ →₀ ℤ) (W : FoamBetween (web H₀) (web H)),
      SameRows m L a K₀ H₀ ∧ SameRows m L a K H ∧ AgreeOutside m L H₀ H ∧ P.IsRealizedBy U W
  swap
  · exact ⟨P, fun H₀ H W h₀ h ho hW => absurd ⟨H₀, H, W, h₀, h, ho, hW⟩ hex⟩
  obtain ⟨J₀, J, Z, hJ₀, hJ, hJo, hZ⟩ := hex
  have clear : ∀ {K H : ℤ × ℤ →₀ ℤ}, SameRows m L a K H → IsClearOutside U (web H) := fun h =>
    h.straight'.isClearOutside hU
  have arcs : ∀ {K H : ℤ × ℤ →₀ ℤ}, SameRows m L a K H → IsArcEnd U (web H) := fun h =>
    h.straight'.isArcEnd hU
  have inner : ∀ {K J H : ℤ × ℤ →₀ ℤ}, SameRows m L a K J → SameRows m L a K H →
      innerSegments U (web J) = innerSegments U (web H) := fun h h' =>
    (h.innerSegments_eq hU).symm.trans (h'.innerSegments_eq hU)
  have hs := hU.strictConvex
  refine ⟨sandwichTerm U (web J₀) (web J) (innerTerm U P), fun H₀ H W h₀ h ho hW =>
    ⟨⟨sandwichFoam W, ?_, colourMatrix_sandwich W⟩, fun G₀ G hG₀ hG hGo => ?_⟩⟩
  · rw [sandwichTerm_congr (clear hJ₀) (clear h₀) (clear hJ) (clear h) (inner hJ₀ h₀) (inner hJ h)]
    exact isRealizedBy_sandwich hs.convex (clear h₀) (clear h) (outerSegments_eq hU ho)
      (isRealizedBy_innerTerm hs hW) (hasInnerDots_innerTerm U P)
  · refine exists_isRealizedBy_outside hs hU.isClosed ?_ ?_ (inner hJ₀ hG₀) (inner hJ hG)
      (outerSegments_eq hU hJo) (outerSegments_eq hU hGo) (fun e e' => hGo.thickness_eq hU)
      (fun z hz hw => ?_) (hasCentralDots_innerTerm hs hZ) (isRealizedBy_innerTerm hs hZ)
    · simp [arcs hJ₀, arcs hJ, arcs hG₀, arcs hG]
    · simp [clear hJ₀, clear hJ, clear hG₀, clear hG]
    · obtain ⟨e, ht, hh, he⟩ := hG₀.straight'.exists_inner hU hz hw
      obtain ⟨e', -, -, q⟩ : ((web G₀).tail e, (web G₀).head e, (web G₀).thickness e) ∈
        innerSegments U (web J₀) := inner hJ₀ hG₀ ▸ ⟨e, ht, hh, rfl⟩
      simp only [Prod.mk.injEq] at q
      exact mem_iUnion.2 ⟨e', q.1 ▸ q.2.1 ▸ he⟩

/-- **A piece between ladders is realised whatever lies outside.** -/
theorem IsSurrounding.exists_realisations (hU : IsLadderDisc m p.length a U)
    (hpq : p.length = q.length) (ℓ : Labels m) (P : LocalTerm N) :
    ∃ S : LocalTerm N, ∀ (H₀ H : ℤ × ℤ →₀ ℤ) (W : FoamBetween (web H₀) (web H)),
      IsSurrounding ℓ p q a H₀ H → P.IsRealizedBy U W →
        (∃ W' : FoamBetween (web H₀) (web H), S.IsRealizedBy U W' ∧
          colourMatrix N W' = colourMatrix N W) ∧
        ∀ G₀ G : ℤ × ℤ →₀ ℤ, IsSurrounding ℓ p q a G₀ G →
          ∃ V : FoamBetween (web G₀) (web G), S.IsRealizedBy U V := by
  by_cases hex : ∃ K₀ K : ℤ × ℤ →₀ ℤ, IsSurrounding ℓ p q a K₀ K
  swap
  · exact ⟨P, fun H₀ H W h => absurd ⟨H₀, H, h⟩ hex⟩
  obtain ⟨K₀, K, hK⟩ := hex
  obtain ⟨S, hS⟩ := Sl2.exists_realisations hU K₀ K P
  refine ⟨S, fun H₀ H W h hW => ?_⟩
  obtain ⟨h₁, h₂⟩ := hS H₀ H W (hK.sameRows hpq h).1 (hK.sameRows hpq h).2 h.agree hW
  exact ⟨h₁, fun G₀ G hG => h₂ G₀ G (hK.sameRows hpq hG).1 (hK.sameRows hpq hG).2 hG.agree⟩

end FoamCat.Sl2
