import Canon.Lemmas.KhovanovRozansky.InducedMap
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Class

/-!
# Morphisms of one class

Two morphisms of the complexes of marked link diagrams that have the same class on link homology
induce proportional maps.

## Main results

* `FurtherTheorems.TangleCobordism.HasClass.exists_represents_sub`.
-/

open CategoryTheory KhovanovRozansky
open scoped DirectSum

noncomputable section

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m : LinkMarking X} {m' : LinkMarking Y}

/-- The zero chain represents the class zero. -/
theorem represents_zero_zero (ε : ZMod 2) (i j : ℤ) :
    Represents n X ε i j (0 : (minimalMarking X).Chain n) 0 :=
  represents_zero_of_eq (x := 0) (z := 0) (fun γ a ha => by simp at ha) (map_zero _)
    (fun γ a ha => by simp at ha) (map_zero _) (by rw [map_zero, map_zero, add_zero])

/-- A morphism of given degrees that has a class induces it in these degrees. -/
theorem HasClass.exists_induces {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    {φ : homologyObject n X ⟶ homologyObject n Y} (h : HasClass f φ) {p : ZMod 2} {q : ℤ}
    (hf : m.IsChainMap n m' p 0 q f) :
    ∃ g : {g : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous g d},
      DiscMatching.Induces (X := X) (Y := Y) ⟨m, m', ⊥, ⊥⟩ n p 0 q f g.1 ∧ φ = Quot.mk _ g := by
  obtain ⟨p', q', g, hg, rfl⟩ := h
  refine ⟨g, ⟨hf, fun ε i j v z hv => ?_⟩, rfl⟩
  obtain ⟨z', e, r⟩ := hg.2 ε i j v z hv
  by_cases hpq : p' = p ∧ q' = q
  · obtain ⟨rfl, rfl⟩ := hpq
    exact ⟨z', e, r⟩
  have h0 : f v = 0 := by
    refine Finsupp.ext fun γ => ?_
    by_contra hγ
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 fun e => hγ (MvPolynomial.support_eq_empty.1 e)
    obtain ⟨K, hK, -⟩ := hg.1
    obtain ⟨K', hK', -⟩ := hf
    have h1 := hK ε i j v hv.1 γ a ha
    have h2 := hK' ε i j v hv.1 γ a ha
    exact hpq ⟨add_left_cancel (h1.1.symm.trans h2.1), add_left_cancel (h1.2.2.symm.trans h2.2.2)⟩
  rw [h0, map_zero] at r ⊢
  obtain rfl := r.eq (represents_zero_zero _ _ _)
  exact ⟨0, by rw [e, map_zero, map_zero], represents_zero_zero _ _ _⟩

/-- Two morphisms of one class are proportional on classes. -/
theorem HasClass.exists_represents_sub {f f' : m.Chain n →ₗ[ℚ] m'.Chain n}
    {φ : homologyObject n X ⟶ homologyObject n Y} (h : HasClass f φ) (h' : HasClass f' φ)
    {p : ZMod 2} {q : ℤ} (hf : m.IsChainMap n m' p 0 q f) (hf' : m.IsChainMap n m' p 0 q f') :
    ∃ u : ℚ, u ≠ 0 ∧ ∀ ε i j v z,
      DiscMatching.IsCycleOver (X := X) (Y := Y) ⟨m, m', ⊥, ⊥⟩ n ε i j v z →
        Represents n Y (ε + p) i (j + q) (m'.forget n ((f' - u • f) v)) 0 := by
  obtain ⟨g, hg, rfl⟩ := h.exists_induces hf
  obtain ⟨g', hg', e⟩ := h'.exists_induces hf'
  obtain ⟨u, hu⟩ : ∃ u : ℚˣ, g'.1 = u • g.1 := by
    have hr : Equivalence fun f g : {f : (⨁ a : ℤ × ℤ,
        ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d} => ∃ u : ℚˣ, g.1 = u • f.1 :=
      ⟨fun f => ⟨1, (one_smul _ _).symm⟩,
        fun ⟨u, hu⟩ => ⟨u⁻¹, by rw [hu, inv_smul_smul]⟩,
        fun ⟨u, hu⟩ ⟨v, hv⟩ => ⟨v * u, by rw [hv, hu, mul_smul]⟩⟩
    exact hr.eqvGen_iff.1 (Quot.eqvGen_exact e)
  refine ⟨u, u.ne_zero, fun ε i j v z hv => ?_⟩
  obtain ⟨y, e₁, r₁⟩ := (DiscMatching.induces_zero_iff.1 hg).2 ε i j v z hv
  obtain ⟨y', e₂, r₂⟩ := (DiscMatching.induces_zero_iff.1 hg').2 ε i j v z hv
  have h1 : y' = (u : ℚ) • y := by
    have h2 : DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2))
        (i, j + q) y' = DirectSum.lof ℚ (ℤ × ℤ)
          (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)) (i, j + q) ((u : ℚ) • y) := by
      rw [← e₂, hu, LinearMap.smul_apply, e₁, map_smul]
      rfl
    exact DirectSum.of_injective (β := fun a : ℤ × ℤ =>
      ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)) (i, j + q) h2
  have h2 := r₂.add (r₁.smul (-(u : ℚ)))
  rw [h1, neg_smul, neg_smul, add_neg_cancel, ← sub_eq_add_neg, ← map_smul, ← map_sub] at h2
  exact h2

end FurtherTheorems.TangleCobordism
