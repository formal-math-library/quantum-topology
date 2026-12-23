/-
Scalars that kill an edge of the disoriented cube.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleDiscs

/-!
# Scalars that kill an edge of the cube

The saddle along an edge of the disoriented cube splits a circle or merges two.  With a disc at one
of these circles it consists of cylinders, so a scalar that kills the edge kills the states at its
two ends.

## Main results

* `FurtherTheory.smul_id_eq_zero_of_edgeMap`
-/

noncomputable section

open CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Function

namespace FurtherTheory

section Retract

variable {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C] [Linear R C]
  {X Y Z : C} {r : R}

/-- A scalar that kills an isomorphism kills the identities of its two ends. -/
theorem smul_id_eq_zero_of_isIso {f : X ⟶ Y} [IsIso f] (h : r • f = 0) :
    r • 𝟙 X = 0 ∧ r • 𝟙 Y = 0 := by
  rw [← IsIso.hom_inv_id f, ← IsIso.inv_hom_id f, ← Linear.smul_comp, ← Linear.comp_smul, h,
    Limits.zero_comp, Limits.comp_zero]
  exact ⟨rfl, rfl⟩

/-- A scalar that kills an object kills the sums of its copies. -/
theorem smul_id_eq_zero_of_sum {p p₁ : X ⟶ Z} {q q₁ : Z ⟶ X} (hp : p ≫ q₁ + p₁ ≫ q = 𝟙 X)
    (h : r • 𝟙 Z = 0) : r • 𝟙 X = 0 := by
  have key : ∀ (f : X ⟶ Z) (g : Z ⟶ X), r • f ≫ g = 0 := fun f g => by
    rw [← Category.comp_id f, Category.assoc, ← Linear.comp_smul, ← Linear.smul_comp, h,
      Limits.zero_comp, Limits.comp_zero]
  rw [← hp, smul_add, key, key, add_zero]

end Retract

/-- A map from a set with more elements than are reached takes two of them to one. -/
theorem exists_ne_map_eq_of_surjective {A B K : Type*} [Finite A] [Finite B] {f : A → K} {g : B → K}
    (hg : Surjective g) (h : Nat.card B < Nat.card A) : ∃ a a', a' ≠ a ∧ f a = f a' := by
  by_contra! hf
  have := Finite.of_surjective g hg
  exact h.not_ge ((Nat.card_le_card_of_injective f fun a a' e => by_contra fun ha =>
    hf a a' (Ne.symm ha) e).trans (Nat.card_le_card_of_surjective g hg))

variable {R : Type} [CommRing R] {ω : Rˣ} {P : PD} {o : P.Orientation} {s : P.State}
  {k : P.Crossing} {r : R}

/-- **An edge of the disoriented cube is faithful on scalars**: one that kills the edge kills the
states at its two ends. -/
theorem smul_id_eq_zero_of_edgeMap (hk : s k = false)
    (h : r • P.edgeMap o R ω s (update s k true) = 0) :
    r • 𝟙 (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) = 0 ∧
      r • 𝟙 (DisCob.of (P.disorientedSmoothing o (update s k true)) : DisCob R ω) = 0 := by
  obtain ⟨hc, hχ⟩ := connects_saddleSurface (o := o) hk rfl
  rcases KhovanovB.PlanarCube.card_circle_update P.isPlanar s k hk with ⟨-, hn⟩ | ⟨-, hn⟩ <;>
    rw [← natCard_endCycle (o := o), ← natCard_endCycle (o := o)] at hn
  · obtain ⟨c₀, c₁, hne, e⟩ := exists_ne_map_eq_of_surjective hc.upper
      (f := (P.saddleSurface o s _).lowerComp) (by omega)
    obtain ⟨Z, p, p₁, q, q₁, -, hp, -, hq, -⟩ := CircleSplit.exists_discs (R := R)
      (exists_markPotential P o s) c₀ ω
    have := isIso_comp_edgeMap (ω := ω) (q := q) hk rfl
      (hq (exists_markPotential _ _ _) hc (fun _ => rfl) hχ c₁ hne e)
    obtain ⟨h₀, h₁⟩ := smul_id_eq_zero_of_isIso (r := r)
      (f := q ≫ P.edgeMap o R ω s (update s k true))
      (by rw [← Linear.comp_smul, h, Limits.comp_zero])
    exact ⟨smul_id_eq_zero_of_sum hp h₀, h₁⟩
  · obtain ⟨c₀, c₁, hne, e⟩ := exists_ne_map_eq_of_surjective hc.lower
      (f := (P.saddleSurface o s (update s k true)).upperComp) (by omega)
    obtain ⟨Z, p, p₁, q, q₁, -, hp, hs, -⟩ := CircleSplit.exists_discs (R := R)
      (exists_markPotential P o (update s k true)) c₀ ω
    have := isIso_edgeMap_comp (ω := ω) (p := p) hk rfl
      (hs (exists_markPotential _ _ _) hc (fun _ => rfl) hχ c₁ hne e)
    obtain ⟨h₀, h₁⟩ := smul_id_eq_zero_of_isIso (r := r)
      (f := P.edgeMap o R ω s (update s k true) ≫ p)
      (by rw [← Linear.smul_comp, h, Limits.zero_comp])
    exact ⟨h₀, smul_id_eq_zero_of_sum hp h₁⟩

end FurtherTheory
