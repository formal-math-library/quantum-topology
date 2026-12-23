import Canon.Lemmas.StableHomotopy.FundamentalLoops

/-!
# Iterated structure maps of a spectrum

The structure maps of a spectrum `X` give maps `[0, 1]^j × X_b → X_(b+j)`, and these express the
homomorphisms of the colimit that defines the homotopy groups, and the fundamental loops of a
sphere spectrum.

## Main results

* `FurtherProofs.ReflectionComparison.iteratedStructMap`: the iterated structure map.
* `FurtherProofs.ReflectionComparison.exists_bonding_mk_eq`: the homomorphisms of the colimit on
  a loop.
* `FurtherProofs.ReflectionComparison.loop_prependCube`: the fundamental loops.
-/

universe u

open scoped unitInterval Topology

namespace FurtherProofs.ReflectionComparison

/-- The point of the cube `[0, 1]^(a+j)` whose first `j` coordinates are those of `s`, and whose
last ones are those of `t`. -/
def prependCube {a : ℕ} : (j : ℕ) → (Fin j → I) → (Fin a → I) → (Fin (a + j) → I)
  | 0, _, t => t
  | j + 1, s, t => Fin.cons (s 0) (prependCube j (fun i => s i.succ) t)

variable {a : ℕ}

/-- The first coordinate is that of the first factor. -/
theorem prependCube_succ (j : ℕ) (s : Fin (j + 1) → I) (t : Fin a → I) :
    prependCube (j + 1) s t =
      (Fin.cons (s 0) (prependCube j (fun i => s i.succ) t) : Fin (a + j + 1) → I) :=
  rfl

/-- The point depends continuously on both factors. -/
theorem continuous_prependCube (j : ℕ) :
    Continuous fun z : (Fin j → I) × (Fin a → I) => prependCube j z.1 z.2 := by
  induction j with
  | zero => exact continuous_snd
  | succ j ih =>
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero =>
      change Continuous fun z : (Fin (j + 1) → I) × (Fin a → I) => z.1 0
      exact (continuous_apply 0).comp continuous_fst
    | succ i =>
      exact (continuous_apply i).comp (ih.comp ((continuous_pi fun i =>
        (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd))

/-- The point lies on the boundary when one of the factors does. -/
theorem prependCube_mem_boundary_iff (j : ℕ) (s : Fin j → I) (t : Fin a → I) :
    prependCube j s t ∈ Cube.boundary (Fin (a + j)) ↔
      s ∈ Cube.boundary (Fin j) ∨ t ∈ Cube.boundary (Fin a) := by
  induction j with
  | zero => exact ⟨Or.inr, fun h => h.resolve_left fun ⟨i, _⟩ => i.elim0⟩
  | succ j ih =>
    have h : s ∈ Cube.boundary (Fin (j + 1)) ↔
        (s 0 = 0 ∨ s 0 = 1) ∨ (fun i => s i.succ) ∈ Cube.boundary (Fin j) := Fin.exists_fin_succ
    exact Fin.exists_fin_succ.trans ((or_congr_right (ih _)).trans
      (or_assoc.symm.trans (or_congr_left h.symm)))

/-- Every point of the cube is of this kind. -/
theorem exists_prependCube_eq (j : ℕ) (u : Fin (a + j) → I) :
    ∃ s t, prependCube (a := a) j s t = u := by
  induction j with
  | zero => exact ⟨default, u, rfl⟩
  | succ j ih =>
    obtain ⟨s, t, h⟩ := ih fun i => u i.succ
    exact ⟨(Fin.cons (u 0) s : Fin (j + 1) → I), t,
      (congrArg (Fin.cons (α := fun _ => I) (u 0)) h).trans
        (Fin.cons_self_tail (α := fun _ => I) u)⟩

/-- The point determines both factors. -/
theorem prependCube_injective (j : ℕ) {s s' : Fin j → I} {t t' : Fin a → I}
    (h : prependCube j s t = prependCube j s' t') : s = s' ∧ t = t' := by
  induction j with
  | zero => exact ⟨Subsingleton.elim _ _, h⟩
  | succ j ih =>
    obtain ⟨h0, h1⟩ := Fin.cons_injective2 (α := fun _ => I) h
    obtain ⟨h2, h3⟩ := ih h1
    refine ⟨?_, h3⟩
    rw [← Fin.cons_self_tail s, ← Fin.cons_self_tail s']
    exact congrArg₂ (Fin.cons (α := fun _ => I)) h0 h2

variable (X : SequentialSpectrum.{u}) {b : ℕ}

/-- The composite `[0, 1]^j × X_b → X_(b+j)` of structure maps. -/
def iteratedStructMap (b : ℕ) : (j : ℕ) → (Fin j → I) → X.space b → X.space (b + j)
  | 0, _, x => x
  | j + 1, s, x => X.structMap (b + j) (s 0, iteratedStructMap b j (fun i => s i.succ) x)

/-- The homomorphisms of the colimit, on the class of a loop. -/
theorem exists_bonding_mk_eq (γ : GenLoop (Fin (a + 2)) (X.space b) (X.base b)) (j : ℕ) :
    ∃ Γ : GenLoop (Fin (a + 2 + j)) (X.space (b + j)) (X.base (b + j)),
      X.bonding a b 0 j (Nat.zero_le j) (Quotient.mk _ γ) = Quotient.mk _ Γ ∧
        ∀ s t, Γ (prependCube j s t) = iteratedStructMap X b j s (γ t) := by
  induction j with
  | zero => exact ⟨γ, X.bonding_self a b 0 _, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨Γ, hΓ, h⟩ := ih
    refine ⟨X.suspendLoop (b + j) (a + 2 + j) Γ, ?_, fun s t => ?_⟩
    · exact (X.bonding_succ a b (Nat.zero_le j) _).trans
        (congrArg (X.suspensionHom (b + j) (a + 2 + j)) hΓ)
    · exact congrArg (fun x => X.structMap (b + j) (s 0, x)) (h _ t)

/-- The fundamental loops are given by the iterated structure maps. -/
theorem loop_prependCube {A : SequentialSpectrum.{u}} (F : A.FundamentalLoops)
    (b j : ℕ) (s : Fin j → I) (v : Fin b → I) :
    F.loop (b + j) (prependCube j s v) = iteratedStructMap A b j s (F.loop b v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (F.structMap_loop (b + j) (s 0) _).symm.trans
      (congrArg (fun x => A.structMap (b + j) (s 0, x)) (ih _))

end FurtherProofs.ReflectionComparison
