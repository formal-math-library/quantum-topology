import Canon.Lemmas.Homology.PageComputation

/-!
# Maps between the terms of the spectral sequences of filtered complexes

A map of three-term pieces `A → B → C` of filtered complexes, which commutes with the
differentials and respects the filtrations, induces a map between the terms `E_r^p` at the
middle modules. Its injectivity and surjectivity are read on representatives. The three modules
of a piece lie in one universe, as the terms of a complex do.

## Main definitions and statements

* `FilteredComplex.pageMap`: the induced map `E_r^p → E_r^p`.
* `FilteredComplex.pageMap_injective_iff`, `FilteredComplex.pageMap_surjective_iff`: the
  criteria on representatives.
-/

namespace FilteredComplex

universe u v w

variable {R : Type u} [Ring R]
variable {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
variable {A' B' C' : Type w} [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C']

section

variable {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} {dIn' : A' →ₗ[R] B'} {dOut' : B' →ₗ[R] C'}
  {FA : ℤ → Submodule R A} {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C}
  {FA' : ℤ → Submodule R A'} {FB' : ℤ → Submodule R B'} {FC' : ℤ → Submodule R C'}
  {fA : A →ₗ[R] A'} {fB : B →ₗ[R] B'} {fC : C →ₗ[R] C'}

/-- A map of filtered complexes carries `Z_r^p` into `Z_r^p`. -/
theorem map_mem_cycles (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB) (hfB : ∀ q, FB q ≤ (FB' q).comap fB)
    (hfC : ∀ q, FC q ≤ (FC' q).comap fC) {r p : ℤ} {z : B} (hz : z ∈ cycles dOut FB FC r p) :
    fB z ∈ cycles dOut' FB' FC' r p := by
  refine mem_cycles.mpr ⟨hfB _ (mem_cycles.mp hz).1, ?_⟩
  rw [← LinearMap.comp_apply, ← hOut]
  exact hfC _ (mem_cycles.mp hz).2

/-- A map of filtered complexes carries the denominator of `E_r^p` into the denominator of
`E_r^p`. -/
theorem map_mem_boundaries (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
    (hfA : ∀ q, FA q ≤ (FA' q).comap fA) (hfB : ∀ q, FB q ≤ (FB' q).comap fB)
    (hfC : ∀ q, FC q ≤ (FC' q).comap fC) {r p : ℤ} {z : B}
    (hz : z ∈ boundaries dIn dOut FA FB FC r p) :
    fB z ∈ boundaries dIn' dOut' FA' FB' FC' r p := by
  obtain ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩ := mem_boundaries.mp hz
  refine mem_boundaries.mpr ⟨fB a, fA b, hfB _ ha1, ?_, hfA _ hb1, ?_, ?_⟩
  · rw [← LinearMap.comp_apply, ← hOut]
    exact hfC _ ha2
  · rw [← LinearMap.comp_apply, ← hIn]
    exact hfB _ hb2
  · rw [map_add, ← LinearMap.comp_apply, hIn, LinearMap.comp_apply]

end

variable (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (dIn' : A' →ₗ[R] B') (dOut' : B' →ₗ[R] C')
  (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
  (FA' : ℤ → Submodule R A') (FB' : ℤ → Submodule R B') (FC' : ℤ → Submodule R C')
  (fA : A →ₗ[R] A') (fB : B →ₗ[R] B') (fC : C →ₗ[R] C')
  (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
  (hfA : ∀ q, FA q ≤ (FA' q).comap fA) (hfB : ∀ q, FB q ≤ (FB' q).comap fB)
  (hfC : ∀ q, FC q ≤ (FC' q).comap fC) (r p : ℤ)

/-- The map between the terms `E_r^p` of two spectral sequences, at the middle modules of
`A → B → C` and `A' → B' → C'`, induced by maps `fA`, `fB`, `fC` that commute with the
differentials and respect the filtrations: the class of `z` goes to the class of `fB z`. -/
def pageMap : page dIn dOut FA FB FC r p →ₗ[R] page dIn' dOut' FA' FB' FC' r p :=
  Submodule.mapQ _ _
    (fB.restrict (p := cycles dOut FB FC r p) (q := cycles dOut' FB' FC' r p)
      fun _ hz => map_mem_cycles hOut hfB hfC hz)
    fun _ hz => map_mem_boundaries hIn hOut hfA hfB hfC hz

/-- The map between the terms `E_r^p` is injective exactly when an element of `Z_r^p` whose
image lies in the denominator of `E_r^p` lies in the denominator. -/
theorem pageMap_injective_iff :
    Function.Injective
        (pageMap dIn dOut dIn' dOut' FA FB FC FA' FB' FC' fA fB fC hIn hOut hfA hfB hfC r p) ↔
      ∀ y ∈ cycles dOut FB FC r p, fB y ∈ boundaries dIn' dOut' FA' FB' FC' r p →
        y ∈ boundaries dIn dOut FA FB FC r p := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h y hy hfy
    have h0 := h (Submodule.Quotient.mk ⟨y, hy⟩) (by
      change (Submodule.Quotient.mk _ : page dIn' dOut' FA' FB' FC' r p) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact hfy)
    rw [Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  · intro h x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk _ : page dIn' dOut' FA' FB' FC' r p) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx ⊢
    exact h y y.2 hx

/-- The map between the terms `E_r^p` is surjective exactly when every element of `Z_r^p` of
the target differs from the image of an element of `Z_r^p` of the source by an element of the
denominator of `E_r^p`. -/
theorem pageMap_surjective_iff :
    Function.Surjective
        (pageMap dIn dOut dIn' dOut' FA FB FC FA' FB' FC' fA fB fC hIn hOut hfA hfB hfC r p) ↔
      ∀ y' ∈ cycles dOut' FB' FC' r p, ∃ y ∈ cycles dOut FB FC r p,
        y' - fB y ∈ boundaries dIn' dOut' FA' FB' FC' r p := by
  constructor
  · intro h y' hy'
    obtain ⟨x, hx⟩ := h (Submodule.Quotient.mk ⟨y', hy'⟩)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨y, y.2, ?_⟩
    change (Submodule.Quotient.mk _ : page dIn' dOut' FA' FB' FC' r p) = _ at hx
    rw [Submodule.Quotient.eq] at hx
    have h2 := neg_mem hx
    rw [neg_sub] at h2
    exact h2
  · intro h x'
    obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ x'
    obtain ⟨y, hy, hyy⟩ := h y' y'.2
    refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, ?_⟩
    change (Submodule.Quotient.mk _ : page dIn' dOut' FA' FB' FC' r p) = _
    rw [Submodule.Quotient.eq]
    have h2 := neg_mem hyy
    rw [neg_sub] at h2
    exact h2

end FilteredComplex
