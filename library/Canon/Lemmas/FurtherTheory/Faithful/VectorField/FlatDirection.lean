/-
Directions in which the leading terms of all invariant holomorphic vector fields vanish.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Along

/-!
# Directions without leading terms

Let `J a` be a family of complex structures on a manifold, and consider for each of them the
holomorphic vector fields that are invariant under given maps `τ χ`.  When all of them vanish to
the order `l + 1` at the point `m`, the directions `w` in which all leading terms are zero form a
vector space.  The diffeomorphisms that permute the complex structures and normalise the maps carry
these directions to each other.

## Main definitions

* `FurtherTheory.Faithful.IsInvariantField`: the vector fields;
* `FurtherTheory.Faithful.IsFlatDirection`: the directions;
* `FurtherTheory.Faithful.IsFieldSymmetry`: the diffeomorphisms.

## Main result

* `FurtherTheory.Faithful.IsFlatDirection.map`
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Λ Θ : Type*} (J : Λ → M → E → E) (τ : Θ → M → M)

/-- The vector field `X` is holomorphic for the complex structure `J a` and invariant under the
maps `τ χ`. -/
def IsInvariantField (a : Λ) (X : M → E) : Prop :=
  IsHolomorphicField I (J a) X ∧ ∀ χ m, dSelf I (τ χ) m (X m) = X (τ χ m)

/-- At the point `m` the invariant fields vanish to the order `l + 1`, and their leading terms are
zero as soon as the first argument is `w`. -/
def IsFlatDirection (l : ℕ) (m : M) (w : E) : Prop :=
  ∀ a X, IsInvariantField I J τ a X → HasZeroOfOrder I (J a) X (l + 1) m ∧
    ∀ v : Fin (l + 1) → E, v 0 = w → leadingTerm I (J a) X (l + 1) m v = 0

/-- A diffeomorphism that permutes the complex structures and normalises the maps `τ χ`. -/
structure IsFieldSymmetry (T : M ≃ₜ M) : Prop where
  contMDiff : ContMDiff I I ∞ T
  contMDiff_symm : ContMDiff I I ∞ T.symm
  exists_complexStructure : ∀ a, ∃ a', ∀ m v, dSelf I T m (J a' m v) = J a (T m) (dSelf I T m v)
  exists_twist : ∀ χ, ∃ χ', ∀ m, T (τ χ m) = τ χ' (T m)

variable {I J τ} {l : ℕ} {m : M} {w w' : E}

/-- Directions without leading terms form a vector space. -/
theorem IsFlatDirection.smul_add (h : IsFlatDirection I J τ l m w)
    (h' : IsFlatDirection I J τ l m w') (c : ℝ) : IsFlatDirection I J τ l m (c • w + w') :=
  fun a X hX => by
  have h1 := (h a X hX).1
  refine ⟨h1, fun v hv => ?_⟩
  obtain ⟨N, z, hz, hm, -⟩ := id h1
  have e : ∀ u : E, vectorIn I z m (leadingTerm I (J a) X (l + 1) m (update v 0 u)) =
      iteratedFDeriv ℂ (l + 1) (fieldIn I z X) (z m)
        (update (fun i => vectorIn I z m (v i)) 0 (vectorIn I z m u)) := fun u => by
    rw [h1.vectorIn_leadingTerm hX.1 hz hm]
    exact congrArg _ (funext fun i => apply_update (fun _ => vectorIn I z m) v 0 u i)
  refine hz.vectorIn_injective hm ?_
  have h2 := e (c • w + w')
  rw [vectorIn_add, vectorIn_smul, ← Complex.coe_smul, ContinuousMultilinearMap.map_update_add,
    ContinuousMultilinearMap.map_update_smul, ← e, ← e, (h a X hX).2 _ (update_self _ _ _),
    (h' a X hX).2 _ (update_self _ _ _), ← hv, update_eq_self] at h2
  rw [h2]
  exact funext fun a' => by simp [vectorIn]

section Map

variable {T : M ≃ₜ M} (hT : IsFieldSymmetry I J τ T) (hτ : ∀ χ, ContMDiff I I ∞ (τ χ))

include hT hτ

/-- An invariant field is the image of an invariant field under a symmetry. -/
theorem IsFieldSymmetry.exists_field {a : Λ} {X : M → E} (hX : IsInvariantField I J τ a X) :
    ∃ a' X', (∀ m v, dSelf I T m (J a' m v) = J a (T m) (dSelf I T m v)) ∧
      IsInvariantField I J τ a' X' ∧ ∀ m, dSelf I T m (X' m) = X (T m) := by
  obtain ⟨a', ha'⟩ := hT.exists_complexStructure a
  have h1 : ∀ m v, dSelf I T m (dSelf I T.symm (T m) v) = v := fun m v => by
    simpa using dSelf_symm_dSelf (T := T.symm) hT.contMDiff_symm hT.contMDiff (T m) v
  refine ⟨a', fun m => dSelf I T.symm (T m) (X (T m)), ha', ⟨hX.1.map (T := T.symm)
    hT.contMDiff_symm hT.contMDiff (dSelf_symm_complexStructure hT.contMDiff hT.contMDiff_symm ha'),
    fun χ m => ?_⟩, fun m => h1 m _⟩
  obtain ⟨χ', hχ'⟩ := hT.exists_twist χ
  have hd : ∀ {S : M → M}, ContMDiff I I ∞ S → ∀ m, MDifferentiableAt I I S m := fun h m =>
    (h m).mdifferentiableAt (by simp)
  have h2 : ∀ v, dSelf I T (τ χ m) (dSelf I (τ χ) m v) = dSelf I (τ χ') (T m) (dSelf I T m v) :=
    fun v => by
      have e := mfderiv_comp m (hd hT.contMDiff (τ χ m)) (hd (hτ χ) m)
      have e' := mfderiv_comp m (hd (hτ χ') (T m)) (hd hT.contMDiff m)
      rw [show T ∘ τ χ = τ χ' ∘ T from funext hχ'] at e
      exact congrArg (fun L : E →L[ℝ] E => L v) (e.symm.trans e')
  rw [← dSelf_symm_dSelf hT.contMDiff hT.contMDiff_symm (τ χ m)
    (dSelf I (τ χ) m (dSelf I T.symm (T m) (X (T m)))), h2, h1, hX.2, ← hχ']

/-- **Symmetries preserve the directions without leading terms.** -/
theorem IsFlatDirection.map (h : IsFlatDirection I J τ l m w) :
    IsFlatDirection I J τ l (T m) (dSelf I T m w) := fun a X hX => by
  obtain ⟨a', X', ha', hX', hTX⟩ := hT.exists_field hτ hX
  have h1 := leadingTerm_map hT.contMDiff hT.contMDiff_symm ha' hX'.1 hX.1 hTX (h a' X' hX').1
  refine ⟨h1.1, fun v hv => ?_⟩
  have h2 : ∀ v, dSelf I T m (dSelf I T.symm (T m) v) = v := fun v => by
    simpa using dSelf_symm_dSelf (T := T.symm) hT.contMDiff_symm hT.contMDiff (T m) v
  have h3 := h1.2 fun i => dSelf I T.symm (T m) (v i)
  simp only [h2] at h3
  rw [h3, (h a' X' hX').2, map_zero]
  rw [hv, dSelf_symm_dSelf hT.contMDiff hT.contMDiff_symm]

end Map

end FurtherTheory.Faithful

end
