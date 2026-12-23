/-
Official triples that are triples of cords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Triple

/-!
# Data whose triple is the triple of cords

The counts of holomorphic discs of official data give a triple.  When it is isomorphic to the triple
of cords of a peripheral pair, up to signs of the classes of the torus, then data with isomorphic
triples have isomorphic groups.

## Main definitions

* `KnotContact.Cord.IsCordTriple D t`: the triple of the data is the triple of cords.

## Main results

* `KnotContact.Cord.IsCordTriple.exists_mulEquiv`
-/

noncomputable section

namespace KnotContact

section Compare

variable {R R' R'' M M' M'' N N' N'' X X' X'' Y Y' Y'' : Type} [Ring R] [Ring R'] [Ring R'']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [AddCommGroup M''] [Module R'' M'']
  [AddCommGroup N] [Module Rᵐᵒᵖ N] [AddCommGroup N'] [Module R'ᵐᵒᵖ N'] [AddCommGroup N'']
  [Module R''ᵐᵒᵖ N''] {torus : Multiplicative (ℤ × ℤ) → R} {left : X → M} {right : Y → N}
  {product : X → Y → R} {torus' : Multiplicative (ℤ × ℤ) → R'} {left' : X' → M'} {right' : Y' → N'}
  {product' : X' → Y' → R'} {torus'' : Multiplicative (ℤ × ℤ) → R''} {left'' : X'' → M''}
  {right'' : Y'' → N''} {product'' : X'' → Y'' → R''}

theorem AreIsomorphicFixingTorus.symm
    (h : AreIsomorphicFixingTorus torus left right product torus' left' right' product') :
    AreIsomorphicFixingTorus torus' left' right' product' torus left right product := by
  obtain ⟨f, g, h, hg, hh, hf, hp⟩ := h
  refine ⟨f.symm, g.symm, h.symm, fun r x => ?_, fun r y => ?_, fun γ => ?_,
    fun x' y' x y hx hy => ?_⟩
  · rw [g.symm_apply_eq, hg, f.apply_symm_apply, g.apply_symm_apply]
  · rw [h.symm_apply_eq, hh, f.apply_symm_apply, h.apply_symm_apply]
  · rw [f.symm_apply_eq, hf]
  · rw [f.symm_apply_eq, hp x y x' y' (g.symm_apply_eq.1 hx).symm (h.symm_apply_eq.1 hy).symm]

/-- Signs of the classes of the torus may be moved to the other side. -/
theorem areIsomorphicFixingTorus_smul_iff (s s' : Multiplicative (ℤ × ℤ) → ℤˣ) :
    AreIsomorphicFixingTorus (fun γ => s γ • torus γ) left right product (fun γ => s' γ • torus' γ)
      left' right' product' ↔
    AreIsomorphicFixingTorus torus left right product (fun γ => (s γ * s' γ) • torus' γ) left'
      right' product' := by
  have key (f : R ≃+* R') (γ) :
      f (s γ • torus γ) = s' γ • torus' γ ↔ f (torus γ) = (s γ * s' γ) • torus' γ := by
    rw [Units.smul_def, map_zsmul, ← Units.smul_def, ← smul_left_cancel_iff (s γ), smul_smul,
      smul_smul, Int.units_mul_self, one_smul]
  simp only [AreIsomorphicFixingTorus, key]

theorem AreIsomorphicFixingTorus.trans
    (h : AreIsomorphicFixingTorus torus left right product torus' left' right' product')
    (h' : AreIsomorphicFixingTorus torus' left' right' product' torus'' left'' right'' product'')
    (hl : Function.Surjective left') (hr : Function.Surjective right') :
    AreIsomorphicFixingTorus torus left right product torus'' left'' right'' product'' := by
  obtain ⟨f, g, h, hg, hh, hf, hp⟩ := h
  obtain ⟨f', g', h', hg', hh', hf', hp'⟩ := h'
  refine ⟨f.trans f', g.trans g', h.trans h', fun r x => ?_, fun r y => ?_, fun γ => ?_,
    fun x y x'' y'' hx hy => ?_⟩
  · simp [hg, hg']
  · simp [hh, hh']
  · simp [hf, hf']
  · obtain ⟨x', hx'⟩ := hl (g (left x))
    obtain ⟨y', hy'⟩ := hr (h (right y))
    exact (congrArg f' (hp x y x' y' hx'.symm hy'.symm)).trans
      (hp' x' y' x'' y'' (hx' ▸ hx) (hy' ▸ hy))

end Compare

section Surjective

variable {A₀ A₁ B B' : Type} (dA : A₁ → ChordAlgebra A₀) (dB : B' → B →₀ ChordAlgebra A₀)

theorem toCokernelRing_surjective : Function.Surjective (toCokernelRing dA) :=
  RingQuot.mkRingHom_surjective _

theorem leftClass_surjective : Function.Surjective (leftClass dA dB) := fun y => by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := Finsupp.mapRange_surjective _ (map_zero _) (toCokernelRing_surjective dA) z
  exact ⟨x, rfl⟩

theorem rightClass_surjective : Function.Surjective (rightClass dA dB) := fun y => by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := Finsupp.mapRange_surjective _ (map_zero _) (toCokernelRing_surjective dA) z
  exact ⟨x, rfl⟩

end Surjective

namespace Cord

open LinkChoices

variable {G G' : Type} [Group G] [Group G'] {t : Multiplicative (ℤ × ℤ) →* G}
  {t' : Multiplicative (ℤ × ℤ) →* G'} {K K' : SpaceKnot} {D : LinkChoices K}
  {D' : LinkChoices K'}

/-- The triple of the data is the triple of cords of the peripheral pair `t`, up to signs of the
classes of the torus: discs are oriented with a spin structure of the conormal torus, which cords do
not see. -/
def IsCordTriple (D : LinkChoices K) (t : Multiplicative (ℤ × ℤ) →* G) : Prop :=
  ∃ (hD : D.HasFiniteCounts) (χ : Multiplicative (ℤ × ℤ) →* ℤˣ),
    AreIsomorphicFixingTorus (torusClass (dA hD))
      (leftClass (dA hD) (dB hD) : _ → ModKp hD) (rightClass (dA hD) (dC hD) : _ → ModPK hD)
      (lowestProduct hD) (fun γ => χ γ • torus t γ) (id : ToKnot t → _) (id : FromKnot t → _)
      (product t)

/-- Data with isomorphic triples have isomorphic groups. -/
theorem IsCordTriple.exists_mulEquiv (hG' : UniqueProds G') (h : IsCordTriple D t)
    (h' : IsCordTriple D' t') (hDD' : D.IsomorphicFixingTorus D') :
    ∃ φ : G ≃* G', ∀ γ, φ (t γ) = t' γ := by
  obtain ⟨hD, χ, h⟩ := h
  obtain ⟨hD', χ', h'⟩ := h'
  obtain ⟨hD₁, hD₁', h₁⟩ := hDD'
  exact exists_mulEquiv_of_areIsomorphic t t' hG' ((areIsomorphicFixingTorus_smul_iff _ _).1
    ((h.symm.trans h₁ (leftClass_surjective _ _) (rightClass_surjective _ _)).trans h'
      (leftClass_surjective _ _) (rightClass_surjective _ _)))

end Cord

end KnotContact

end
