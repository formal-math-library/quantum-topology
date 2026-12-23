import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideLinear

/-!
# Morphisms and homotopies of a tangle and of its closure

The equations of a morphism of complexes of factorizations and of a null homotopy hold for maps of
the closures if and only if they hold for the maps inside.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism.ClosureDatum

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X X' : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ D₁' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking X'}
  {c : ClosureDatum D₀ D₁ m} {c' : ClosureDatum D₀ D₁' m'}

section inside

variable {f K : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.KeepsOutside c' f) (γ : MirrorIndex n D₀)

include hf

/-- The part of a map that commutes with the differentials of factorizations does so. -/
theorem factorDifferential_inside_of_forall {s : ℤ}
    (h : ∀ v, m'.factorDifferential n (f v) = s • f (m.factorDifferential n v)) (v : D₁.Chain n) :
    D₁'.factorDifferential n (c.inside c' γ f v) =
      s • c.inside c' γ f (D₁.factorDifferential n v) := by
  rw [hf.factorDifferential_inside, h, map_zsmul, hf.inside_factorDifferential]

/-- The part of a map that commutes with the differentials of the complexes up to a homotopy does
so. -/
theorem edgeDifferential_inside_of_forall (hK : c.KeepsOutside c' K) {s t : ℤ}
    (h : ∀ v, m'.edgeDifferential n (f v) - s • f (m.edgeDifferential n v) =
      m'.factorDifferential n (K v) + t • K (m.factorDifferential n v)) (v : D₁.Chain n) :
    D₁'.edgeDifferential n (c.inside c' γ f v) - s • c.inside c' γ f (D₁.edgeDifferential n v) =
      D₁'.factorDifferential n (c.inside c' γ K v) +
        t • c.inside c' γ K (D₁.factorDifferential n v) := by
  rw [hf.edgeDifferential_inside, hf.inside_edgeDifferential, ← map_zsmul, ← map_sub, h, map_add,
    map_zsmul, hK.factorDifferential_inside, hK.inside_factorDifferential]

/-- The part of a null homotopic map is null homotopic by the parts of the homotopies. -/
theorem inside_eq_of_forall {g : m.Chain n →ₗ[ℚ] m'.Chain n} (hK : c.KeepsOutside c' K)
    (h : ∀ v, g v = m'.edgeDifferential n (f v) + f (m.edgeDifferential n v) +
      (m'.factorDifferential n (K v) + K (m.factorDifferential n v))) (v : D₁.Chain n) :
    c.inside c' γ g v = D₁'.edgeDifferential n (c.inside c' γ f v) +
      c.inside c' γ f (D₁.edgeDifferential n v) +
      (D₁'.factorDifferential n (c.inside c' γ K v) +
        c.inside c' γ K (D₁.factorDifferential n v)) := by
  rw [hf.edgeDifferential_inside, hf.inside_edgeDifferential, hK.factorDifferential_inside,
    hK.inside_factorDifferential, inside_apply, h, map_add, map_add, map_add]

end inside

section extends'

variable {f K : m.Chain n →ₗ[ℚ] m'.Chain n} {g k : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {p : ZMod 2}
  {i : ℤ} (hf : c.Extends c' g f)
  (hg : ∀ ρ v, g (gradingChain ρ v) = paritySign (koszul ρ (p, i)) • gradingChain ρ (g v))

include hf hg

/-- The extension of a map that commutes with the differentials of factorizations does so. -/
theorem Extends.factorDifferential_of_forall
    (h : ∀ v, D₁'.factorDifferential n (g v) = paritySign p • g (D₁.factorDifferential n v))
    (v : m.Chain n) :
    m'.factorDifferential n (f v) = paritySign p • f (m.factorDifferential n v) := by
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero, smul_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw, smul_add]
  | h₂ γ q v =>
    rw [← sub_eq_zero, hf.factorDifferential_sub hg, h, sub_self, map_zero]

/-- The extension of a map that commutes with the differentials of the complexes up to a homotopy
does so. -/
theorem Extends.edgeDifferential_of_forall (hK : c.Extends c' k K)
    (hk : ∀ ρ v, k (gradingChain ρ v) =
      paritySign (koszul ρ (p + 1, i + 1)) • gradingChain ρ (k v))
    (h : ∀ v, D₁'.edgeDifferential n (g v) - (i.negOnePow : ℤ) • g (D₁.edgeDifferential n v) =
      D₁'.factorDifferential n (k v) + paritySign p • k (D₁.factorDifferential n v))
    (v : m.Chain n) :
    m'.edgeDifferential n (f v) - (i.negOnePow : ℤ) • f (m.edgeDifferential n v) =
      m'.factorDifferential n (K v) + paritySign p • K (m.factorDifferential n v) := by
  have hp : paritySign p = -paritySign (p + 1) := by rw [paritySign_add_one, neg_neg]
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero, smul_zero, sub_zero, add_zero]
  | h₁ v w hv hw =>
    simp only [map_add, smul_add, add_sub_add_comm, hv, hw]
    abel
  | h₂ γ q v =>
    rw [← paritySign_intCast, hf.edgeDifferential_sub hg, paritySign_intCast, h, hp, neg_smul,
      neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, hK.factorDifferential_sub hk]

omit hg in
/-- The extension of a null homotopic map is null homotopic by the extensions of the homotopies. -/
theorem Extends.eq_of_forall {η : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {H : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hH : c.Extends c' η H)
    (hη : ∀ ρ v, η (gradingChain ρ v) = paritySign (koszul ρ (0, 1)) • gradingChain ρ (η v))
    (hK : c.Extends c' k K)
    (hk : ∀ ρ v, k (gradingChain ρ v) = paritySign (koszul ρ (1, 0)) • gradingChain ρ (k v))
    (h : ∀ v, g v = D₁'.edgeDifferential n (η v) + η (D₁.edgeDifferential n v) +
      (D₁'.factorDifferential n (k v) + k (D₁.factorDifferential n v))) (v : m.Chain n) :
    f v = m'.edgeDifferential n (H v) + H (m.edgeDifferential n v) +
      (m'.factorDifferential n (K v) + K (m.factorDifferential n v)) := by
  have h₁ : paritySign 1 = -1 := rfl
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero, add_zero]
  | h₁ v w hv hw =>
    simp only [map_add, hv, hw]
    abel
  | h₂ γ q v =>
    have e₁ := hH.edgeDifferential_sub hη γ q v
    have e₂ := hK.factorDifferential_sub hk γ q v
    rw [h₁, neg_one_smul, neg_one_smul, sub_neg_eq_add, sub_neg_eq_add] at e₁ e₂
    rw [e₁, e₂, ← map_add, ← h, hf]

end extends'

end FurtherTheorems.TangleCobordism.ClosureDatum
