/-
Pointed fusion theories and pointed categories.
-/
import Canon.LatticeConjectures.Pointed
import Canon.Lemmas.LatticeConjectures.CarrierCard
import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.TensorCat.InvertibleIso

/-!
# Pointed fusion theories and pointed categories

The category of a fusion theory is pointed exactly when the theory is: the label `b` is inverse
to `a` when the product of the simple objects of `a` and `b` has the basis of the unit, and an
inverse of a simple object contains the antiparticle once.

## Main results

* `LatticeConjectures.isPointed_iff_isPointed_obj`: `T` is pointed if and only if the category
  `T.Obj` is.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Isomorphic objects have as many basis vectors at each label. -/
theorem card_carrier_eq_of_iso {X Y : T.Obj} (e : X ≅ Y) (c : M) :
    Fintype.card (X.carrier c) = Fintype.card (Y.carrier c) := by
  have h₁ : e.hom c * e.inv c = 1 := congrFun e.hom_inv_id c
  have h₂ : e.inv c * e.hom c = 1 := congrFun e.inv_hom_id c
  have h := Matrix.trace_mul_comm (e.hom c) (e.inv c)
  rw [h₁, h₂, Matrix.trace_one, Matrix.trace_one] at h
  exact_mod_cast h

/-- The category of a fusion theory is pointed exactly when the theory is. -/
theorem isPointed_iff_isPointed_obj (T : FusionTheory M) :
    IsPointed T ↔ TensorCat.IsPointed T.Obj := by
  refine ⟨fun h X hX => ?_, fun h a => ?_⟩
  · obtain ⟨a, ⟨e⟩⟩ := exists_iso_simpleObj X hX
    obtain ⟨b, hb⟩ := h a
    have key : ∀ x y, (∀ c, Fintype.card (T.V x y c) = if c = T.one then 1 else 0) →
        Nonempty (simpleObj T x ⊗ simpleObj T y ≅ 𝟙_ T.Obj) := fun x y hxy =>
      ⟨isoOfEquiv fun c => Fintype.equivOfCardEq <|
        (Fintype.card_congr (splittingEquiv x y c)).trans
          ((hxy c).trans (card_carrier_simpleObj T.one c).symm)⟩
    obtain ⟨e₁⟩ := key a b fun c => (hb c).1
    obtain ⟨e₂⟩ := key b a fun c => (hb c).2
    exact (TensorCat.IsInvertible.of_tensorIso e₁ e₂).of_iso e.symm
  · obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ :=
      (exists_exactPairing_isIso_iff _).1 (h _ (simple_simpleObj (T := T) a))
    have h₁ : ∀ c, ∑ b, Fintype.card (Y.carrier b) * Fintype.card (T.V a b c) =
        if c = T.one then 1 else 0 := fun c => by
      rw [← card_carrier_simpleObj (T := T) T.one c]
      refine Eq.trans ?_ (card_carrier_eq_of_iso e₁ c)
      simp [card_carrier_tensor, card_carrier_simpleObj]
    have h₂ : ∀ c, ∑ b, Fintype.card (Y.carrier b) * Fintype.card (T.V b a c) =
        if c = T.one then 1 else 0 := fun c => by
      rw [← card_carrier_simpleObj (T := T) T.one c]
      refine Eq.trans ?_ (card_carrier_eq_of_iso e₂ c)
      simp [card_carrier_tensor, card_carrier_simpleObj]
    -- the inverse contains the antiparticle
    obtain ⟨b, -, hb⟩ : ∃ b ∈ Finset.univ,
        Fintype.card (Y.carrier b) * Fintype.card (T.V a b T.one) ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [h₁, if_pos rfl]; exact one_ne_zero)
    obtain ⟨hy, hv⟩ := mul_ne_zero_iff.1 hb
    obtain ⟨ψ⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hv)
    obtain rfl := T.eq_dual_of_V_one ψ
    have hle : ∀ (V : M → M → ℕ), (∀ c, ∑ b, Fintype.card (Y.carrier b) * V b c =
        if c = T.one then 1 else 0) → 0 < V (T.dual a) T.one →
        ∀ c, V (T.dual a) c = if c = T.one then 1 else 0 := by
      intro V hV hpos c
      have hc : V (T.dual a) c ≤ if c = T.one then 1 else 0 :=
        le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hy))
          (hV c ▸ Finset.single_le_sum (f := fun b => Fintype.card (Y.carrier b) * V b c)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      split_ifs at hc ⊢ with hone
      · subst hone
        omega
      · omega
    exact ⟨T.dual a, fun c => ⟨
      hle (fun b c => Fintype.card (T.V a b c)) h₁ (Nat.pos_of_ne_zero hv) c,
      hle (fun b c => Fintype.card (T.V b a c)) h₂ (Fintype.card_pos_iff.2 ⟨T.cupRev a⟩) c⟩⟩

end LatticeConjectures
