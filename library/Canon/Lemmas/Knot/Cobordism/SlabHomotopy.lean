/-
Link cobordisms carried to each other by a homotopy of the slab relative to its two ends.
-/
import Canon.Knot.CobordismStack
import Canon.Knot.CobordismCylinder

/-!
# Homotopy of link cobordisms relative to the boundary

Two link cobordisms are related when a homotopy of the identity, through continuous maps of
`ℝ³ × [0, 1]` to itself that fix both ends, carries one surface onto the other.  The maps need not
be injective, so a component of a surface may pass through another one.  The relation contains
isotopy relative to the boundary and is compatible with stacking; it is coarser than isotopy, and
it serves to test that link cobordisms are counted up to isotopy and not up to homotopy.

## Main definitions

* `Knot.LinkCobordism.IsSlabHomotopic`: homotopy relative to the boundary.
-/

open scoped Manifold ContDiff

namespace Knot

namespace LinkCobordism

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- A homotopy `F u` of the identity of `ℝ³ × ℝ` by continuous maps that fix the points of height
at most `0` or at least `1` and keep the slab between them carries `S` onto `S'`. -/
def IsSlabHomotopic (S S' : LinkCobordism L₀ L₁) : Prop :=
  ∃ F : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) → EuclideanSpace ℝ (Fin 3) × ℝ,
    Continuous (fun w : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => F w.1 w.2) ∧
      (∀ p, F 0 p = p) ∧ (∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → F u p = p) ∧
      (∀ u p, 0 ≤ p.2 → p.2 ≤ 1 → 0 ≤ (F u p).2 ∧ (F u p).2 ≤ 1) ∧
      F 1 '' S.carrier = S'.carrier

/-- Isotopic cobordisms are homotopic relative to the boundary. -/
theorem IsotopicB.isSlabHomotopic {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') :
    S.IsSlabHomotopic S' := by
  obtain ⟨ψ, hψ, hψ0, hfix, him, -⟩ := h
  refine ⟨fun u => ψ u, hψ.continuous, hψ0, hfix, fun u p h h' => ?_, him⟩
  by_contra hout
  rw [not_and_or, not_le, not_le] at hout
  have := (ψ u).injective (hfix u _ (hout.imp le_of_lt le_of_lt))
  simp only at hout
  rw [show ψ u p = p from this] at hout
  rcases hout with h'' | h'' <;> linarith

/-- Homotopy relative to the boundary of the second of two cobordisms passes to the stack. -/
theorem IsSlabHomotopic.stack_right (S : LinkCobordism L₀ L₁) {T T' : LinkCobordism L₁ L₂}
    (hT : T.IsSlabHomotopic T') : (S.stack T).IsSlabHomotopic (S.stack T') := by
  obtain ⟨F, hF, h0, hfix, hs, him⟩ := hT
  -- the homotopy, squeezed into the heights above `1 / 2`
  set G : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) → EuclideanSpace ℝ (Fin 3) × ℝ := fun u p =>
    if p.2 ≤ 1 / 2 then p
    else ((F u (p.1, 2 * p.2 - 1)).1, ((F u (p.1, 2 * p.2 - 1)).2 + 1) / 2) with hG
  have hlow : ∀ u p, p.2 ≤ 1 / 2 → G u p = p := fun u p h => if_pos h
  have hhigh : ∀ u p, 1 / 2 ≤ p.2 →
      G u p = ((F u (p.1, 2 * p.2 - 1)).1, ((F u (p.1, 2 * p.2 - 1)).2 + 1) / 2) := by
    intro u p h
    rcases eq_or_lt_of_le h with h' | h'
    · rw [hlow u p h'.ge, hfix u _ (Or.inl (by show 2 * p.2 - 1 ≤ 0; linarith))]
      exact Prod.ext rfl (by show p.2 = (2 * p.2 - 1 + 1) / 2; ring)
    · exact if_neg (not_le.2 h')
  have hfixG : ∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → G u p = p := by
    rintro u p (h | h)
    · exact hlow u p (by linarith)
    · rw [hhigh u p (by linarith), hfix u _ (Or.inr (by show 1 ≤ 2 * p.2 - 1; linarith))]
      exact Prod.ext rfl (by show (2 * p.2 - 1 + 1) / 2 = p.2; ring)
  refine ⟨G, ?_, fun p => ?_, hfixG, fun u p hp hp' => ?_, ?_⟩
  · refine continuous_if_le (continuous_snd.comp continuous_snd) continuous_const
      continuous_snd.continuousOn (Continuous.continuousOn ?_) (fun w hw => ?_)
    · have h1 : Continuous fun w : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
          (w.1, (w.2.1, 2 * w.2.2 - 1)) := by fun_prop
      have h2 := hF.comp h1
      exact h2.fst.prodMk ((h2.snd.add continuous_const).div_const _)
    · have hw' : w.2.2 = 1 / 2 := hw
      have e := hhigh w.1 w.2 hw'.ge
      rwa [hlow w.1 w.2 hw'.le] at e
  · rcases le_total p.2 (1 / 2) with h | h
    · exact hlow 0 p h
    · rw [hhigh 0 p h, h0]
      exact Prod.ext rfl (by show (2 * p.2 - 1 + 1) / 2 = p.2; ring)
  · rcases le_total p.2 (1 / 2) with h | h
    · rw [hlow u p h]
      exact ⟨hp, hp'⟩
    · rw [hhigh u p h]
      have := hs u (p.1, 2 * p.2 - 1) (by show 0 ≤ 2 * p.2 - 1; linarith)
        (by show 2 * p.2 - 1 ≤ 1; linarith)
      constructor
      · show 0 ≤ ((F u (p.1, 2 * p.2 - 1)).2 + 1) / 2
        linarith [this.1]
      · show ((F u (p.1, 2 * p.2 - 1)).2 + 1) / 2 ≤ 1
        linarith [this.2]
  · ext q
    constructor
    · rintro ⟨p, (⟨h, hp⟩ | ⟨h, hp⟩), rfl⟩
      · rw [hlow 1 p h]
        exact Or.inl ⟨h, hp⟩
      · rw [hhigh 1 p h]
        refine Or.inr ⟨?_, ?_⟩
        · show 1 / 2 ≤ ((F 1 (p.1, 2 * p.2 - 1)).2 + 1) / 2
          rcases le_or_gt p.2 1 with h1 | h1
          · linarith [(hs 1 (p.1, 2 * p.2 - 1) (by show 0 ≤ 2 * p.2 - 1; linarith)
              (by show 2 * p.2 - 1 ≤ 1; linarith)).1]
          · rw [hfix 1 _ (Or.inr (by show 1 ≤ 2 * p.2 - 1; linarith))]
            show 1 / 2 ≤ (2 * p.2 - 1 + 1) / 2
            linarith
        · rw [← him]
          exact ⟨_, hp, Prod.ext rfl (by
            show _ = 2 * (((F 1 (p.1, 2 * p.2 - 1)).2 + 1) / 2) - 1
            ring)⟩
    · rintro (⟨h, hq⟩ | ⟨h, hq⟩)
      · exact ⟨q, Or.inl ⟨h, hq⟩, hlow 1 q h⟩
      · rw [← him] at hq
        obtain ⟨p, hp, hpq⟩ := hq
        have hp0 : 0 ≤ p.2 := by
          by_contra hp0
          rw [hfix 1 p (Or.inl (not_le.1 hp0).le)] at hpq
          have : p.2 = 2 * q.2 - 1 := congrArg Prod.snd hpq
          linarith
        have e : ((p.1, (p.2 + 1) / 2) : EuclideanSpace ℝ (Fin 3) × ℝ).2 = (p.2 + 1) / 2 := rfl
        have e' : 2 * ((p.2 + 1) / 2) - 1 = p.2 := by ring
        refine ⟨(p.1, (p.2 + 1) / 2), Or.inr ⟨by linarith [e], ?_⟩, ?_⟩
        · show (p.1, 2 * ((p.2 + 1) / 2) - 1) ∈ T.carrier
          rwa [e']
        · rw [hhigh 1 _ (by linarith [e]), e, e', hpq]
          exact Prod.ext rfl (by show (2 * q.2 - 1 + 1) / 2 = q.2; ring)

/-- Homotopy relative to the boundary of the first of two cobordisms passes to the stack. -/
theorem IsSlabHomotopic.stack_left {S S' : LinkCobordism L₀ L₁} (hS : S.IsSlabHomotopic S')
    (T : LinkCobordism L₁ L₂) : (S.stack T).IsSlabHomotopic (S'.stack T) := by
  obtain ⟨F, hF, h0, hfix, hs, him⟩ := hS
  -- the homotopy, squeezed into the heights below `1 / 2`
  set G : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) → EuclideanSpace ℝ (Fin 3) × ℝ := fun u p =>
    if p.2 ≤ 1 / 2 then ((F u (p.1, 2 * p.2)).1, (F u (p.1, 2 * p.2)).2 / 2) else p with hG
  have hlow : ∀ u p, p.2 ≤ 1 / 2 →
      G u p = ((F u (p.1, 2 * p.2)).1, (F u (p.1, 2 * p.2)).2 / 2) := fun u p h => if_pos h
  have hhigh : ∀ u p, 1 / 2 ≤ p.2 → G u p = p := by
    intro u p h
    rcases eq_or_lt_of_le h with h' | h'
    · rw [hlow u p h'.ge, hfix u _ (Or.inr (by show 1 ≤ 2 * p.2; linarith))]
      exact Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)
    · exact if_neg (not_le.2 h')
  have hfixG : ∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → G u p = p := by
    rintro u p (h | h)
    · rw [hlow u p (by linarith), hfix u _ (Or.inl (by show 2 * p.2 ≤ 0; linarith))]
      exact Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)
    · exact hhigh u p (by linarith)
  refine ⟨G, ?_, fun p => ?_, hfixG, fun u p hp hp' => ?_, ?_⟩
  · refine continuous_if_le (continuous_snd.comp continuous_snd) continuous_const
      (Continuous.continuousOn ?_) continuous_snd.continuousOn (fun w hw => ?_)
    · have h1 : Continuous fun w : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
          (w.1, (w.2.1, 2 * w.2.2)) := by fun_prop
      have h2 := hF.comp h1
      exact h2.fst.prodMk (h2.snd.div_const _)
    · have hw' : w.2.2 = 1 / 2 := hw
      have e := hhigh w.1 w.2 hw'.ge
      rwa [hlow w.1 w.2 hw'.le] at e
  · rcases le_total p.2 (1 / 2) with h | h
    · rw [hlow 0 p h, h0]
      exact Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)
    · exact hhigh 0 p h
  · rcases le_total p.2 (1 / 2) with h | h
    · rw [hlow u p h]
      have := hs u (p.1, 2 * p.2) (by show 0 ≤ 2 * p.2; linarith)
        (by show 2 * p.2 ≤ 1; linarith)
      constructor
      · show 0 ≤ (F u (p.1, 2 * p.2)).2 / 2
        linarith [this.1]
      · show (F u (p.1, 2 * p.2)).2 / 2 ≤ 1
        linarith [this.2]
    · rw [hhigh u p h]
      exact ⟨hp, hp'⟩
  · ext q
    constructor
    · rintro ⟨p, (⟨h, hp⟩ | ⟨h, hp⟩), rfl⟩
      · rw [hlow 1 p h]
        refine Or.inl ⟨?_, ?_⟩
        · show (F 1 (p.1, 2 * p.2)).2 / 2 ≤ 1 / 2
          rcases le_or_gt 0 p.2 with h1 | h1
          · linarith [(hs 1 (p.1, 2 * p.2) (by show 0 ≤ 2 * p.2; linarith)
              (by show 2 * p.2 ≤ 1; linarith)).2]
          · rw [hfix 1 _ (Or.inl (by show 2 * p.2 ≤ 0; linarith))]
            show 2 * p.2 / 2 ≤ 1 / 2
            linarith
        · rw [← him]
          exact ⟨_, hp, Prod.ext rfl (by
            show _ = 2 * ((F 1 (p.1, 2 * p.2)).2 / 2)
            ring)⟩
      · rw [hhigh 1 p h]
        exact Or.inr ⟨h, hp⟩
    · rintro (⟨h, hq⟩ | ⟨h, hq⟩)
      · rw [← him] at hq
        obtain ⟨p, hp, hpq⟩ := hq
        have hp1 : p.2 ≤ 1 := by
          by_contra hp1
          rw [hfix 1 p (Or.inr (not_le.1 hp1).le)] at hpq
          have : p.2 = 2 * q.2 := congrArg Prod.snd hpq
          linarith
        have e : ((p.1, p.2 / 2) : EuclideanSpace ℝ (Fin 3) × ℝ).2 = p.2 / 2 := rfl
        have e' : 2 * (p.2 / 2) = p.2 := by ring
        refine ⟨(p.1, p.2 / 2), Or.inl ⟨by linarith [e], ?_⟩, ?_⟩
        · show (p.1, 2 * (p.2 / 2)) ∈ S.carrier
          rwa [e']
        · rw [hlow 1 _ (by linarith [e]), e, e', hpq]
          exact Prod.ext rfl (by show 2 * q.2 / 2 = q.2; ring)
      · exact ⟨q, Or.inr ⟨h, hq⟩, hhigh 1 q h⟩

end LinkCobordism

end Knot
