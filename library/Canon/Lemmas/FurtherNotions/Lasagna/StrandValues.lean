/-
The classes of a cable as functions on the colourings of its strands.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringBraids
import Mathlib.Data.Sym.Card

/-!
# The classes of a cable as functions on colourings

In the theory of colourings the homology of a cable is the module of all functions on the colourings
of its strands, and a braid composes them with its permutation.  What the braids keep of a function
are its sums over the colourings that use each colour equally often on the strands of each component
and direction.

## Main definitions and results

* `FurtherNotions.StrandValues.fibreSum`: the sums of a function over the fibres of a map, with
  `ker_fibreSum_le`.
* `FurtherNotions.StrandValues.colourSyms`: how often each colour is used, with
  `exists_perm_of_colourSyms_eq`.
* `FurtherNotions.StrandValues.strandValues`: the values of a class, with `strandValues_braid`.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherNotions.StrandValues

section Functions

variable {R : Type*} [CommRing R] {X Q : Type*} [Fintype X] [DecidableEq X] [DecidableEq Q]

/-- The sums of a function over the fibres of a map. -/
def fibreSum (R : Type*) [CommRing R] (q : X → Q) : (X → R) →ₗ[R] (Q → R) where
  toFun u s := ∑ x with q x = s, u x
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => (Finset.mul_sum ..).symm

/-- A point mass goes to the point mass at the image. -/
theorem fibreSum_single (q : X → Q) (x : X) (r : R) :
    fibreSum R q (Pi.single x r) = Pi.single (q x) r := by
  ext s
  simp only [fibreSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [Pi.single_eq_of_ne hy]) (by simp)]
  simp [Pi.single_apply, eq_comm]

/-- Every function is the function of fibre sums of another one. -/
theorem fibreSum_surjective [Finite Q] {q : X → Q} (hq : Function.Surjective q) :
    Function.Surjective (fibreSum R q) := by
  have := Fintype.ofFinite Q
  intro v
  choose f hf using hq
  refine ⟨∑ s, Pi.single (f s) (v s), ?_⟩
  rw [map_sum]
  simp only [fibreSum_single, hf]
  exact Finset.univ_sum_single v

/-- Functions whose sums over the fibres vanish are combinations of differences of two points of
one fibre. -/
theorem ker_fibreSum_le [Finite Q] {q : X → Q} {S : Submodule R (X → R)}
    (hS : ∀ x y, q x = q y → Pi.single x (1 : R) - Pi.single y 1 ∈ S) :
    LinearMap.ker (fibreSum R q) ≤ S := by
  classical
  have := Fintype.ofFinite Q
  intro u hu
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · rw [Subsingleton.elim u 0]; exact S.zero_mem
  let f : Q → X := fun s => if h : ∃ x, q x = s then h.choose else x₀
  have hf : ∀ x, q (f (q x)) = q x := fun x => by
    have h : ∃ y, q y = q x := ⟨x, rfl⟩
    simp only [f, dif_pos h]
    exact h.choose_spec
  have hsum : u = ∑ x, u x • (Pi.single x (1 : R) - Pi.single (f (q x)) 1) +
      ∑ s, fibreSum R q u s • Pi.single (f s) (1 : R) := by
    have h1 : u = ∑ x, u x • Pi.single x (1 : R) := by
      conv_lhs => rw [← Finset.univ_sum_single u]
      exact Finset.sum_congr rfl fun x _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have h2 : ∑ s, fibreSum R q u s • Pi.single (M := fun _ => R) (f s) (1 : R) =
        ∑ x, u x • Pi.single (f (q x)) (1 : R) := by
      simp only [fibreSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul]
      rw [← Finset.sum_fiberwise (s := Finset.univ) (g := q)]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x hx => by
        rw [(Finset.mem_filter.1 hx).2]
    rw [h2, ← Finset.sum_add_distrib]
    conv_lhs => rw [h1]
    exact Finset.sum_congr rfl fun x _ => by rw [← smul_add, sub_add_cancel]
  rw [hsum, LinearMap.mem_ker.1 hu]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  exact S.sum_mem fun x _ => S.smul_mem _ (hS _ _ (hf x).symm)

end Functions

section Multisets

variable {C : Type*} {n : ℕ}

/-- The multiset of the values of a function on `Fin n`. -/
def valueSym (f : Fin n → C) : Sym C n := ⟨Finset.univ.val.map f, by simp⟩

/-- Every multiset is that of the values of a function. -/
theorem valueSym_surjective : Function.Surjective (valueSym : (Fin n → C) → Sym C n) := by
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with
  | h l =>
  have hl : l.length = n := hs
  subst hl
  refine ⟨l.get, Subtype.ext ?_⟩
  simp [valueSym]

/-- A permutation of the arguments keeps the multiset of values. -/
theorem valueSym_comp (f : Fin n → C) (σ : Equiv.Perm (Fin n)) : valueSym (f ∘ σ) = valueSym f :=
  Subtype.ext ((Multiset.map_map f σ _).symm.trans (congrArg _ (Multiset.map_univ_val_equiv σ)))

/-- Two functions with the same multiset of values differ by a permutation. -/
theorem exists_perm_of_valueSym_eq {f g : Fin n → C} (h : valueSym f = valueSym g) :
    ∃ σ : Equiv.Perm (Fin n), f ∘ σ = g := by
  classical
  have hc : ∀ c, Nonempty ({a // g a = c} ≃ {a // f a = c}) := fun c => by
    refine Fintype.card_eq.1 ?_
    have := congrArg (fun s : Sym C n => Multiset.count c (s : Multiset C)) h
    simp only [valueSym, Sym.coe_mk, Multiset.count_map] at this
    simpa [Fintype.card_subtype, eq_comm, Finset.card_def] using this.symm
  exact ⟨Equiv.ofFiberEquiv fun c => (hc c).some, funext fun a => Equiv.ofFiberEquiv_map _ a⟩

end Multisets

section Colours

variable {C : Type*} {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The multisets of the colours of the strands of each component and direction. -/
def colourSyms (χ : Strand k → C) (i : Fin m) : Sym C (k.1 i) × Sym C (k.2 i) :=
  (valueSym fun j => χ ⟨i, .inl j⟩, valueSym fun j => χ ⟨i, .inr j⟩)

/-- All multisets of colours occur. -/
theorem colourSyms_surjective :
    Function.Surjective (colourSyms : (Strand k → C) → ∀ i, Sym C (k.1 i) × Sym C (k.2 i)) := by
  intro s
  choose f hf using fun i => valueSym_surjective (s i).1
  choose g hg using fun i => valueSym_surjective (s i).2
  exact ⟨fun a => a.2.elim (f a.1) (g a.1), funext fun i => Prod.ext (hf i) (hg i)⟩

/-- A permutation of the strands that keeps component and direction keeps the multisets. -/
theorem colourSyms_comp (χ : Strand k → C) (σ : CablePerm k) :
    colourSyms (χ ∘ σ.onStrands) = colourSyms χ :=
  funext fun i => Prod.ext (valueSym_comp (fun j => χ ⟨i, .inl j⟩) (σ i).1)
    (valueSym_comp (fun j => χ ⟨i, .inr j⟩) (σ i).2)

/-- Colourings with the same multisets differ by such a permutation. -/
theorem exists_perm_of_colourSyms_eq {χ ψ : Strand k → C} (h : colourSyms χ = colourSyms ψ) :
    ∃ σ : CablePerm k, χ ∘ σ.onStrands = ψ := by
  choose f hf using fun i => exists_perm_of_valueSym_eq (congrArg Prod.fst (congrFun h i))
  choose g hg using fun i => exists_perm_of_valueSym_eq (congrArg Prod.snd (congrFun h i))
  refine ⟨fun i => (f i, g i), funext fun a => ?_⟩
  obtain ⟨i, j | j⟩ := a
  · exact congrFun (hf i) j
  · exact congrFun (hg i) j

end Colours

open FloerLinks.ColouringTheory

variable (C : Type) [Finite C] (R : Type) [CommRing R] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
  (k : (Fin m → ℕ) × (Fin m → ℕ))

/-- The values of a class of a cable, of all bidegrees, at the colourings of its strands. -/
def strandValues : (⨁ d, (colouringTheory C R).space (cable T k) d) →ₗ[R] ((Strand k → C) → R) :=
  DirectSum.toModule R (ℤ × ℤ) _ fun d =>
    (LinearEquiv.funCongrLeft R R (colours T).symm).toLinearMap ∘ₗ values C R (cable T k) d

variable {C R}

/-- The values of a homogeneous class. -/
theorem strandValues_of (d : ℤ × ℤ) (v : (colouringTheory C R).space (cable T k) d)
    (χ : Strand k → C) :
    strandValues C R T k (DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p) d v) χ =
      values C R (cable T k) d v ((colours T).symm χ) := by
  rw [strandValues, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

/-- A class of a cable is determined by its values. -/
theorem strandValues_injective : Function.Injective (strandValues C R T k) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx0 : x = DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p) 0 (x 0) := by
    refine DFinsupp.ext fun p => ?_
    rcases eq_or_ne p 0 with rfl | hp
    · exact (DirectSum.of_eq_same
        (β := fun p => (colouringTheory C R).space (cable T k) p) _ _).symm
    · exact eq_of_values_eq ((values_of_ne hp _).trans (values_of_ne hp _).symm)
  refine hx0.trans ((congrArg _ (eq_of_values_eq (funext fun c => ?_))).trans (map_zero _))
  have h := congrFun hx (colours T c)
  rw [hx0, strandValues_of, Equiv.symm_apply_apply] at h
  exact h.trans (congrFun (map_zero (values C R (cable T k) 0)) c).symm

/-- Every function on the colourings of the strands is the value of a class of bidegree `0`. -/
theorem exists_strandValues_eq (u : (Strand k → C) → R) :
    ∃ v : (colouringTheory C R).space (cable T k) 0,
      strandValues C R T k
        (DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p) 0 v) = u := by
  let v : (colouringTheory C R).space (cable T k) 0 :=
    fun c => ConstantTheory.scalar R 0 (u (colours T c))
  refine ⟨v, funext fun χ => (strandValues_of T k 0 v χ).trans ?_⟩
  refine (ConstantTheory.coefficient_scalar R _).trans ?_
  rw [Equiv.apply_symm_apply]

variable (C R) in
/-- **The homology of a cable** in the theory of colourings consists of all functions on the
colourings of the strands. -/
def strandValuesEquiv :
    (⨁ d, (colouringTheory C R).space (cable T k) d) ≃ₗ[R] ((Strand k → C) → R) :=
  LinearEquiv.ofBijective (strandValues C R T k)
    ⟨strandValues_injective T k, fun u => (exists_strandValues_eq T k u).imp' _ fun _ h => h⟩

variable {T k}

/-- A braid composes the values of a class with its permutation. -/
theorem strandValues_braid {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T k) d) (χ : Strand k → C) :
    strandValues C R T k
        (DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p)
          (E.surface.degree 1 fun _ => d)
          ((colouringTheory C R).evaluate E (fun _ => d) fun _ => v)) χ =
      strandValues C R T k (DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p) d v)
        (χ ∘ b.perm.onStrands) := by
  rw [strandValues_of, strandValues_of, values_evaluate_braid hE]
  refine congrArg _ ((colours T).injective (funext fun a => ?_))
  rw [colours_relabel, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

end FurtherNotions.StrandValues

end
