/-
Towers of handles with dual circles in a handlebody.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BirthsAlong
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutCocycles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ModelTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.DualsInBodies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.NestedBodies

/-!
# Towers in a handlebody

A tower of handles has a system of circles on the last surface, and its dual circles make a
handlebody of the last surface from one of the first surface. When each circle of a system has a
dual one that bounds in a given handlebody, there is a tower along the circles that makes this
handlebody.

## Main definitions

* `FurtherProofs.FloerNaturality.Tower.IsAlong`: towers along circles.

## Main results

* `FurtherProofs.FloerNaturality.Tower.IsAlong.isOver`, `Tower.IsAlong.extends_iff`,
  `Tower.IsAlong.upper_towerPair`: their homomorphisms, discs and pairs;
* `FurtherProofs.FloerNaturality.BendTheory.Arrow.IsAlong.exists_tower`: existence.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F : BasedSurface} {G H : Type*} [Group G] [Group H]

/-- The handles of the tower are along the circles in `c`, which die under `ρ`. On the first surface
`ρ` is `ι`, and the dual circles make the handlebody `U` from `X`. -/
inductive Tower.IsAlong (ι : FundamentalGroup F₀ F₀.point →* G) (X : Body F₀) :
    ∀ {F : BasedSurface}, (FundamentalGroup F F.point →* G) → Body F → Set (Set F) → Tower F₀ F →
      Prop
  /-- No handle. -/
  | move {F : BasedSurface} {ρ : FundamentalGroup F F.point →* G} (g : Diffeo F₀ F)
      (h : ρ.comp g.loops = ι) : IsAlong ι X ρ (X.map g.loops) ∅ (.move g .refl)
  /-- One more handle. -/
  | handle {F : BasedSurface} {ρ : FundamentalGroup F F.point →* G} {c : Set (Set F)} (K : Cut F)
      (e : K.Dual) {ρ' : FundamentalGroup K.base K.base.point →* G} {U : Body K.base}
      {t : Tower F₀ K.base} (hK : K.curve.range ∈ c) (hρ : K.Lifts ρ' ρ)
      (ht : IsAlong ι X ρ' U (K.after c) t) : IsAlong ι X ρ (K.addDual e U) c (.handle K e t)

/-- The handlebody before a handle dies when the one with the handle does. -/
theorem Cut.Lifts.le_ker {K : Cut F} {ρ' : FundamentalGroup K.base K.base.point →* G}
    {ρ : FundamentalGroup F F.point →* G} (h : K.Lifts ρ' ρ) {b : Option K.Dual} {U : Body K.base}
    (hU : Cut.add b U ≤ ρ.ker) : U ≤ ρ'.ker :=
  Cut.le_ker_of_add_le (fun p q hp => h.apply_eq p q fun t ht => hp t (.inl ht)) hU

namespace Tower.IsAlong

variable {ι : FundamentalGroup F₀ F₀.point →* G} {X : Body F₀} {U : Body F} {c : Set (Set F)}
  {ρ : FundamentalGroup F F.point →* G} {t : Tower F₀ F} (h : t.IsAlong ι X ρ U c)
include h

/-- The homomorphisms of the tower. -/
theorem isOver {κ : G →* H} (hU : U ≤ (κ.comp ρ).ker) : t.IsOver ι κ ρ := by
  induction h with
  | move g h => exact h
  | handle K e hK hρ _ ih =>
    exact ⟨_, ih ((hρ.comp κ).le_ker (b := some e) hU), hρ, (Cut.bounds_add (some e) _).mono hU⟩

/-- The discs of the tower. -/
theorem extends_iff (hc : F.IsCircleSystem c) {G' : Type} [Group G'] {φ : F → F → G'}
    (hφ : F.IsCocycle φ) : t.Extends φ ↔ ∀ S ∈ c, Killed φ S := by
  induction h with
  | move g h => simp [Tower.Extends]
  | handle K e hK _ _ ih =>
    rw [← Cut.exists_cocycle_iff hc hK hφ]
    exact exists₂_congr fun φ' u => and_congr_right fun h => and_congr_right fun _ =>
      ih (hc.after hK) h

variable {C : Type u} [Category.{v} C] (M : ModelTheory bodyPairs C)

/-- The second handlebody of the pair. -/
theorem upper_towerPair {P : BodyPair F₀} (hP : P.upper = X) :
    BodyPair.upper (M.toBendTheory.towerPair t P) = U := by
  induction h with
  | move g h => exact congrArg (Subgroup.map g.loops) hP
  | handle K e _ _ _ ih => exact congrArg (K.addDual e) ih

end Tower.IsAlong

/-- Nested handlebodies are equal. -/
theorem Body.eq_of_le {U U' : Body F}
    (hU : ∃ (g : ℕ) (u : Fin g → SimpleClosedCurve (𝓡 2) F), U.IsCompleteSystem u)
    (hU' : ∃ (g : ℕ) (u : Fin g → SimpleClosedCurve (𝓡 2) F), U'.IsCompleteSystem u)
    (h : U ≤ U') : U = U' := by
  obtain ⟨g, u, hu⟩ := hU
  obtain ⟨g', u', hu'⟩ := hU'
  obtain rfl := hu.isOfType.genus_unique hu'.isOfType
  exact hu.eq_of_le hu' h

/-- The handlebody before a handle, over which a dual circle bounds. -/
theorem Cut.Dual.exists_addDual {K : Cut F} (e : K.Dual) {U : Body F}
    (hU : ∃ (g : ℕ) (u : Fin g → SimpleClosedCurve (𝓡 2) F), U.IsCompleteSystem u)
    (he : U.Bounds e.curve) (hK : ∃ g, 0 < g ∧ Surface.IsOfType K.base g 0 0) :
    ∃ U₀ : Body K.base, (∃ (g : ℕ) (u : Fin g → SimpleClosedCurve (𝓡 2) K.base),
      U₀.IsCompleteSystem u) ∧ K.addDual e U₀ = U := by
  obtain ⟨g, u, hu⟩ := hU
  obtain ⟨n, hn, hK⟩ := hK
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain rfl := (K.isOfType_succ hK).genus_unique hu.isOfType
  obtain ⟨V, v, hV, rfl⟩ := e.exists_addDual_eq hu he
  exact ⟨V, ⟨_, v, hV⟩, rfl⟩

/-- A handlebody without handles. -/
theorem BodyPair.map_upper_eq {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H} {P : BodyPair F₀}
    (hP : P.upper = (κ.comp ι).ker) {ρ : FundamentalGroup F F.point →* G} {g : Diffeo F₀ F}
    (hg : ρ.comp g.loops = ι) {U : Body F}
    (hU : ∃ (g : ℕ) (u : Fin g → SimpleClosedCurve (𝓡 2) F), U.IsCompleteSystem u)
    (hρ : U ≤ (κ.comp ρ).ker) : P.upper.map g.loops = U :=
  (Body.eq_of_le hU (P.move g).exists_upper fun z hz => by
    obtain ⟨z, rfl⟩ := g.loops_surjective z
    refine ⟨z, ?_, rfl⟩
    rw [hP, ← hg]
    exact hρ hz).symm

variable {C : Type u} [Category.{v} C] {M : ModelTheory bodyPairs C}

/-- **Towers with dual circles in a handlebody.** When composites of births lead along circles that
have dual ones in a handlebody, there is a tower along the circles that makes the handlebody. -/
theorem BendTheory.Arrow.IsAlong.exists_tower {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H}
    {P : BodyPair F₀} (hP : P.upper = (κ.comp ι).ker) {ρ : FundamentalGroup F F.point →* G}
    {c : Set (Set F)} {x : M.toBendTheory.Arrow P F}
    (hx : BendTheory.Arrow.IsAlong (T := M.toBendTheory) ι κ P ρ c x) (hc : F.IsCircleSystem c)
    {U : Body F} (hU : ∃ (g : ℕ) (u : Fin g → SimpleClosedCurve (𝓡 2) F), U.IsCompleteSystem u)
    (hd : U.HasDuals c) (hρ : U ≤ (κ.comp ρ).ker) :
    ∃ t : Tower F₀ F, t.IsAlong ι P.upper ρ U c := by
  induction hx with
  | @move F ρ g h =>
    obtain rfl := BodyPair.map_upper_eq hP h hU hρ
    exact ⟨_, .move g h⟩
  | @handle F ρ c K e ρ' x hK hρ' he hx ih =>
    obtain ⟨δ, hδ, -⟩ := hd.exists_dual hK
    obtain ⟨n, a, ha⟩ := BodyPair.exists_lower x.pair
    obtain ⟨U₀, hU₀, rfl⟩ := δ.exists_addDual hU hδ ⟨n, ha.pos, ha.isOfType⟩
    have hn : U₀.Normal := let ⟨_, _, h⟩ := hU₀; h.isOfSystem.2.2.2.1
    obtain ⟨t, ht⟩ := ih (hc.after hK) hU₀ (hd.after hn hK fun S hS hSK => hc.disjoint hS hK hSK)
      ((hρ'.comp κ).le_ker (b := some δ) hρ)
    exact ⟨_, .handle K δ hK hρ' ht⟩

end FurtherProofs.FloerNaturality

end
