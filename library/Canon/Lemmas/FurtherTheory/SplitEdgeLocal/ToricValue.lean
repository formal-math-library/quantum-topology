import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.GroupValue

/-!
# Loops in the toric code

For graded vector spaces of the group of order two and a plaquette whose boundary runs along no link
twice, one loop carries a configuration to itself and one to the configuration with every link of
the boundary flipped.

## Main results

* `FurtherTheory.StringNet.card_merges_toric`: the number of loops.
-/

universe t

namespace FurtherTheory.StringNet

open TensorCat TensorCat.VecG _root_.StringNet
open scoped Classical

variable {D V E F : Type t} [Fintype D] {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- The word of labels around a vertex is a line. -/
theorem isLine_boundaryWord {G : Type} [Group G] (l : E → SimpleClass (TrivialVecG ℂ G)) (v : V) :
    IsLine (boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v) :=
  isLine_listObj _ (fun _ => (isLine_out _).signed _) _

/-- The cocycle of the toric code. -/
abbrev twoCocycle : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ := 1

/-- For the group of order two a loop changes the degree of a link by its own degree exactly on
the boundary, when that runs along no link twice. -/
theorem merges_toric_iff (p : F) (hp : ∀ h, Γ.face h = p → Γ.face (Γ.flip h) ≠ p)
    (g : Multiplicative (ZMod 2))
    (l l' : E → SimpleClass (TrivialVecG ℂ (Multiplicative (ZMod 2)))) :
    Merges o p g l l' ↔ ∀ e, classDeg ℂ twoCocycle (l' e) =
      classDeg ℂ twoCocycle (l e) * (if PlaquetteHasLink Γ p e then g else 1) := by
  refine forall_congr' fun e => ?_
  have hd : Γ.edge (posDart Γ.dual o e) = e := by
    have h := Classical.choose_spec (Γ.dual.edge_surjective e)
    unfold posDart
    split_ifs
    · exact h
    · exact (Γ.edge_flip_eq _).trans h
  have hinv : ∀ x : Multiplicative (ZMod 2), x⁻¹ = x := by decide
  rw [← vert_flip_eq_vert_next]
  change _ = (if Γ.face (posDart Γ.dual o e) = p then g else 1)⁻¹ * _ *
    (if Γ.face (Γ.flip (posDart Γ.dual o e)) = p then g else 1) ↔ _
  by_cases h₁ : Γ.face (posDart Γ.dual o e) = p
  · rw [if_pos h₁, if_neg (hp _ h₁), if_pos ⟨_, h₁, hd⟩, hinv, mul_one, mul_comm g]
  · by_cases h₂ : Γ.face (Γ.flip (posDart Γ.dual o e)) = p
    · rw [if_neg h₁, if_pos h₂, if_pos ⟨_, h₂, (Γ.edge_flip_eq _).trans hd⟩, inv_one, one_mul]
    · rw [if_neg h₁, if_neg h₂, if_neg, inv_one, one_mul, mul_one]
      rintro ⟨h, hh, he⟩
      rcases (Γ.edge_eq_iff h _).1 (he.trans hd.symm) with hh' | hh'
      · exact h₁ (hh' ▸ hh)
      · exact h₂ (by rwa [hh', Γ.flip_flip])

/-- For the group of order two at most one loop carries the labels `l` to the labels `l'`, when the
boundary runs along no link twice: one does if `l'` is `l`, or `l` with the boundary flipped. -/
theorem card_merges_toric (p : F) (hp : ∀ h, Γ.face h = p → Γ.face (Γ.flip h) ≠ p)
    (l l' : E → SimpleClass (TrivialVecG ℂ (Multiplicative (ZMod 2)))) :
    Nat.card {g : Multiplicative (ZMod 2) // Merges o p g l l'} =
      if (∀ e, l' e = l e) ∨ ∀ e, classDeg ℂ twoCocycle (l' e) = classDeg ℂ twoCocycle (l e) *
        (if PlaquetteHasLink Γ p e then Multiplicative.ofAdd 1 else 1)
      then 1 else 0 := by
  simp only [merges_toric_iff p hp]
  obtain ⟨h₀, he₀⟩ := Γ.face_surjective p
  have hex : PlaquetteHasLink Γ p (Γ.edge h₀) := ⟨h₀, he₀, rfl⟩
  have hunique : ∀ g g' : {g : Multiplicative (ZMod 2) // ∀ e,
      classDeg ℂ twoCocycle (l' e) = classDeg ℂ twoCocycle (l e) *
        (if PlaquetteHasLink Γ p e then g else 1)}, g = g' := fun g g' => Subtype.ext (by
    have h := (g.2 (Γ.edge h₀)).symm.trans (g'.2 (Γ.edge h₀))
    simpa only [if_pos hex, mul_right_inj] using h)
  have heq : (∀ e, l' e = l e) ↔ ∀ e, classDeg ℂ twoCocycle (l' e) =
      classDeg ℂ twoCocycle (l e) * (if PlaquetteHasLink Γ p e then 1 else 1) :=
    forall_congr' fun e => by
      rw [ite_self, mul_one]
      exact (simpleClassEquiv ℂ twoCocycle).symm.injective.eq_iff.symm
  split_ifs with h
  · obtain ⟨g, hg⟩ : ∃ g : Multiplicative (ZMod 2), ∀ e, classDeg ℂ twoCocycle (l' e) =
        classDeg ℂ twoCocycle (l e) * (if PlaquetteHasLink Γ p e then g else 1) :=
      h.elim (fun h => ⟨1, heq.1 h⟩) fun h => ⟨_, h⟩
    exact Nat.card_eq_one_iff_exists.2 ⟨⟨g, hg⟩, fun x => hunique x _⟩
  · refine Nat.card_eq_zero.2 (Or.inl ⟨fun g => h ?_⟩)
    have h2 : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    rcases h2 g.1 with hg | hg
    · exact Or.inl (heq.2 fun e => by simpa [hg] using g.2 e)
    · exact Or.inr fun e => by simpa only [hg] using g.2 e

end FurtherTheory.StringNet
