/-
The identification of chains away from a triangle is unique.
-/
import Canon.Khovanov.TransverseInvariance
import Canon.Lemmas.Khovanov.ResolveRange
import Canon.Lemmas.KhovanovR3.LeePosition

/-!
# The identification away from a triangle

Over the smoothings that it sees, every circle of the second diagram of a third move passes
through a point off the triangle or is a component without crossings, so an identification away
from the triangle is determined on the chains of these smoothings.

## Main results

* `KhovanovB.IsTriangleIdentification.apply_eq`: two identifications agree on these chains.
-/

open Diagram KhovanovR3 Function

namespace KhovanovB

variable {D D' : PD} {o : D.Orientation} {a b c : D.Crossing} {x y z : D.Dart}
  {f : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}

/-- A third move in position is in Lee's position. -/
theorem IsTrianglePosition.isLeePosition (hpos : IsTrianglePosition D o a b c x y z)
    (hf : ∀ k, (f k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    (hΨ : D.IsOmega3At D' x y z f r Ψ) :
    IsLeePosition D D' a b c x y z f r ∧
      ∀ u, Ψ u = KhovanovR3.dartEquiv f r (D.trianglePerm x y z u) := by
  obtain ⟨ha, hb, hc, hx, hyz, hox, hoy, hoz, -⟩ := hpos
  obtain ⟨h12, h23, h13, h1, h2, h3, -, hover, hΨ', hedge', hl⟩ := hΨ
  have hT : IsTriangle D x y z := isTriangle_of_edge h12 h23 h13 h1 h2 h3
  have hedge : ∀ u, D'.edge (KhovanovR3.dartEquiv f r u) = KhovanovR3.dartEquiv f r
      (D.trianglePerm x y z (D.edge (D.trianglePerm x y z u))) := by
    intro u
    have h := hedge' (D.trianglePerm x y z u)
    rw [hΨ', hΨ', trianglePerm_trianglePerm hT] at h
    exact h
  exact ⟨isLeePosition_of_swaps D.isPlanar D'.isPlanar ha hb hc hx hyz h1 h2 h3 hox hoy hoz hf
    (Φ := KhovanovR3.dartEquiv f r) (fun _ => rfl) rfl hedge hover hl, hΨ'⟩

/-- Two enhanced states of the second diagram with the smoothings and labels prescribed by an
enhanced state of the first are equal. -/
theorem eq_of_identified (hpos : IsTrianglePosition D o a b c x y z)
    (hf : ∀ k, (f k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    (hΨ : D.IsOmega3At D' x y z f r Ψ) {S : EnhancedState D}
    (hS : S.state c = true ∨ S.state a = true ∧ S.state b = false) {T T' : EnhancedState D'}
    (hst : ∀ k, T.state (f k) =
      S.state (if S.state c = true then Equiv.swap a b k else k : D.Crossing))
    (hlab : ∀ u, u ≠ x → u ≠ y → u ≠ z → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ z →
      T.labelAt (.inl (Ψ u)) = S.labelAt (.inl u))
    (hloop : ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
      T.labelAt (.inr l') = S.labelAt (.inr l))
    (hst' : ∀ k, T'.state (f k) =
      S.state (if S.state c = true then Equiv.swap a b k else k : D.Crossing))
    (hlab' : ∀ u, u ≠ x → u ≠ y → u ≠ z → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ z →
      T'.labelAt (.inl (Ψ u)) = S.labelAt (.inl u))
    (hloop' : ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
      T'.labelAt (.inr l') = S.labelAt (.inr l)) : T = T' := by
  obtain ⟨hL, hΨ'⟩ := hpos.isLeePosition hf hΨ
  have hrest : RestState b a c false S.state := hS.imp (fun h => by simp [h]) fun h => h.symm
  have hm := hL.isTrianglePair.matches_partnerState hrest
  have hcov : Surjective (D'.circleOf (partnerState b a c false S.state ∘ f.symm)) :=
    D'.circleOf_surjective _
  have hstate : T.state = partnerState b a c false S.state ∘ f.symm := by
    funext k'
    obtain ⟨k, rfl⟩ := f.surjective k'
    rw [hst, comp_apply, Equiv.symm_apply_apply, partnerState]
    by_cases hc : S.state c = true
    · rw [if_pos hc, if_neg (by simp [hc]), comp_apply, Equiv.swap_comm]
    · rw [if_neg hc, if_pos (Bool.eq_false_iff.2 hc)]
  have hstate' : T'.state = T.state := by
    funext k'
    obtain ⟨k, rfl⟩ := f.surjective k'
    rw [hst, hst']
  have hinner : ∀ u, ¬ IsInner x y z u →
      u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ D.edge u ≠ x ∧ D.edge u ≠ y ∧ D.edge u ≠ z := by
    have h0 : ∀ k, IsInner x y z (corner x y z k) := fun k =>
      ⟨(k, 0), by fin_cases k <;> rfl, by simp [chart]⟩
    have h1 : ∀ k, IsInner x y z ((corner x y z k).1, (corner x y z k).2 + 1) := fun k =>
      ⟨(k, 1), by fin_cases k <;> rfl, by simp [chart]⟩
    intro u hu
    refine ⟨fun h => hu (h ▸ h0 0), fun h => hu (h ▸ h0 1), fun h => hu (h ▸ h0 2),
      fun h => hu ?_, fun h => hu ?_, fun h => hu ?_⟩
    · rw [show u = (z.1, z.2 + 1) from Function.Involutive.injective D.edge_edge (h.trans hL.edge_z.symm)]
      exact h1 2
    · rw [show u = (x.1, x.2 + 1) from Function.Involutive.injective D.edge_edge (h.trans hL.edge_x.symm)]
      exact h1 0
    · rw [show u = (y.1, y.2 + 1) from Function.Involutive.injective D.edge_edge (h.trans hL.edge_y.symm)]
      exact h1 1
  obtain ⟨t, g⟩ := T
  obtain ⟨t', g'⟩ := T'
  subst hstate hstate'
  refine congrArg (EnhancedState.mk _) (hm.label_ext hcov fun p => ?_)
  rcases p with ⟨u, hu⟩ | l
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinner u hu
    have e1 := (hlab u h1 h2 h3 h4 h5 h6).trans (hlab' u h1 h2 h3 h4 h5 h6).symm
    rw [hΨ'] at e1
    exact e1
  · exact (hloop l (Fin.cast hL.loops.symm l) rfl).trans
      (hloop' l (Fin.cast hL.loops.symm l) rfl).symm

/-- **Two identifications away from a triangle agree on the chains of the smoothings that they
see.** -/
theorem IsTriangleIdentification.apply_eq (hpos : IsTrianglePosition D o a b c x y z)
    (hf : ∀ k, (f k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    (hΨ : D.IsOmega3At D' x y z f r Ψ)
    {J J' : (EnhancedState D → ℤ) →ₗ[ℤ] (EnhancedState D' → ℤ)}
    (hJ : IsTriangleIdentification D D' a b c x y z f Ψ J)
    (hJ' : IsTriangleIdentification D D' a b c x y z f Ψ J') {v : EnhancedState D → ℤ}
    (hv : ∀ S, v S ≠ 0 → S.state c = true ∨ S.state a = true ∧ S.state b = false) :
    J v = J' v := by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, map_smul]
  by_cases h0 : v S = 0
  · rw [h0, zero_smul, zero_smul]
  obtain ⟨T, hT, h1, h2, h3⟩ := hJ S (hv S h0)
  obtain ⟨T', hT', h1', h2', h3'⟩ := hJ' S (hv S h0)
  simp only [hT, hT', eq_of_identified hpos hf hΨ (hv S h0) h1 h2 h3 h1' h2' h3']

/-- The chains of the part of `v` at a triangle lie over the smoothing `100`. -/
theorem support_of_mem_range (hpos : IsTrianglePosition D o a b c x y z)
    {b₁ : (D.resolve c false).Crossing} (hb₁ : (b₁ : ℕ) = b)
    {a₂ : ((D.resolve c false).resolve b₁ false).Crossing} (ha₂ : (a₂ : ℕ) = a)
    {v : EnhancedState D → ℤ}
    (hv : v ∈ LinearMap.range (resolveIncl ℤ D c false ∘ₗ
      resolveIncl ℤ (D.resolve c false) b₁ false ∘ₗ
      resolveIncl ℤ ((D.resolve c false).resolve b₁ false) a₂ true))
    (S : EnhancedState D) (hS : v S ≠ 0) :
    S.state c = true ∨ S.state a = true ∧ S.state b = false := by
  have h := (mem_range_resolveIncl_last_three D a b c hpos.1 hpos.2.1 hpos.2.2.1 b₁ hb₁ false
    a₂ ha₂ true v).1 hv S hS
  exact Or.inr ⟨h.2.2, h.2.1⟩

/-- The chains of the part of `w` at a triangle lie over the smoothing `1` of the last
crossing. -/
theorem support_of_mem_range_resolveIncl {w : EnhancedState D → ℤ}
    (hw : w ∈ LinearMap.range (resolveIncl ℤ D c true)) (S : EnhancedState D) (hS : w S ≠ 0) :
    S.state c = true ∨ S.state a = true ∧ S.state b = false :=
  Or.inl ((mem_range_resolveIncl ℤ).1 hw S hS)

end KhovanovB
