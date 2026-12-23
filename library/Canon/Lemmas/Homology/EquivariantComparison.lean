/-
Comparison of equivariant chain maps out of a complex with a permuted basis.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Abel

/-!
# Comparison of equivariant chain maps

Let a group `G` permute the bases `S n` of a chain complex of free abelian groups, and act on an
augmented complex `T` that is exact. An equivariant map in degree zero whose values have
augmentation one extends to an equivariant chain map, as soon as the stabiliser of every basis
element of positive degree is trivial (`EquivariantChain.exists_chainMap`). Two such chain maps
that agree on the elements of degree zero with non-trivial stabiliser give the same value of
every invariant cochain that vanishes on boundaries, on every chain whose boundary is zero in the
coinvariants (`EquivariantChain.value_eq`). This is the comparison theorem of homological
algebra in the form used for the fundamental class of a complex with ideal vertices.

## Main results

* `EquivariantChain.exists_equivariant_section`: an equivariant choice.
* `EquivariantChain.exists_chainMap`: existence of an equivariant chain map.
* `EquivariantChain.exists_homotopy`: two of them are equivariantly homotopic.
* `EquivariantChain.value_eq`: they give the same values on cycles of the coinvariants.
-/

open Finsupp

namespace EquivariantChain

variable {G : Type*} [Group G]

/-- An equivariant choice: if an equivariant relation admits at every point a value fixed by the
stabiliser of the point, then it contains the graph of an equivariant map. -/
theorem exists_equivariant_section {X Y : Type*} [MulAction G X] [MulAction G Y]
    (P : X → Y → Prop) (hP : ∀ (g : G) x y, P x y → P (g • x) (g • y))
    (h : ∀ x, ∃ y, P x y ∧ ∀ g : G, g • x = x → g • y = y) :
    ∃ f : X → Y, (∀ (g : G) x, f (g • x) = g • f x) ∧ ∀ x, P x (f x) := by
  choose y hy hfix using h
  have hrep : ∀ x : X, ∃ g : G,
      g • (Quotient.out (Quotient.mk'' x : MulAction.orbitRel.Quotient G X)) = x := fun x => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp
      (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' x : MulAction.orbitRel.Quotient G X)))
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  choose γ hγ using hrep
  set r : X → X := fun x => Quotient.out (Quotient.mk'' x : MulAction.orbitRel.Quotient G X)
  refine ⟨fun x => γ x • y (r x), fun g x => ?_, fun x => ?_⟩
  · have hr : r (g • x) = r x := by
      simp only [r]
      exact congrArg Quotient.out (Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩))
    have h1 : γ (g • x) • r x = g • x := by rw [← hr]; exact hγ _
    have h2 : ((g * γ x)⁻¹ * γ (g • x)) • r x = r x := by
      rw [mul_smul, h1, inv_smul_eq_iff, mul_smul, hγ x]
    have h3 := hfix (r x) _ h2
    simp only [hr]
    rwa [mul_smul, inv_smul_eq_iff, mul_smul] at h3
  · simpa only [r, hγ x] using hP (γ x) _ _ (hy (r x))

/-- The extension of an equivariant map from a basis to the free group on it is equivariant. -/
theorem linearCombination_mapDomain_smul {X A : Type*} [MulAction G X] [AddCommGroup A]
    [DistribMulAction G A] (f : X → A) (hf : ∀ (g : G) x, f (g • x) = g • f x) (g : G)
    (z : X →₀ ℤ) :
    linearCombination ℤ f (mapDomain (g • ·) z) = g • linearCombination ℤ f z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [mapDomain_add, ha, hb, smul_add]
  | single x n => simp [mapDomain_single, linearCombination_single, hf, smul_comm g n]

/-- A map that is constant on orbits takes the value zero on a chain that is zero in the
coinvariants. -/
theorem linearCombination_eq_zero_of_mapDomain_eq_zero {X A : Type*} [MulAction G X]
    [AddCommGroup A] (f : X → A) (hf : ∀ (g : G) x, f (g • x) = f x) {z : X →₀ ℤ}
    (hz : mapDomain (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) z = 0) :
    linearCombination ℤ f z = 0 := by
  let f' : MulAction.orbitRel.Quotient G X → A := Quotient.lift f fun a b hab => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hab
    exact hf g b
  have : linearCombination ℤ f z =
      linearCombination ℤ f' (mapDomain (Quotient.mk'' : X → _) z) := by
    rw [linearCombination_mapDomain]
    rfl
  rw [this, hz, map_zero]

variable {S : ℕ → Type*} [∀ n, MulAction G (S n)] {T : ℕ → Type*} [∀ n, AddCommGroup (T n)]
  [∀ n, DistribMulAction G (T n)]

/-- A chain map from the complex with bases `S` and boundary `d` to the complex `(T, δ)`, given on
the bases. -/
structure IsChainMap (d : ∀ n, S (n + 1) → S n →₀ ℤ) (δ : ∀ n, T (n + 1) →+ T n)
    (f : ∀ n, S n → T n) : Prop where
  /-- The map is equivariant. -/
  equivariant : ∀ n (g : G) s, f n (g • s) = g • f n s
  /-- The map commutes with the boundaries. -/
  comm : ∀ n s, δ n (f (n + 1) s) = linearCombination ℤ (f n) (d n s)

variable {d : ∀ n, S (n + 1) → S n →₀ ℤ} {δ : ∀ n, T (n + 1) →+ T n} {ε : T 0 →+ ℤ}

omit [∀ n, MulAction G (S n)] [∀ n, DistribMulAction G (T n)] in
/-- Linear extensions of a family commuting with the boundaries on the bases commute with them
on all chains. -/
theorem boundary_linearCombination {n : ℕ} {a : S (n + 1) → T (n + 1)} {b : S n → T n}
    (h : ∀ s, δ n (a s) = linearCombination ℤ b (d n s)) (z : S (n + 1) →₀ ℤ) :
    δ n (linearCombination ℤ a z) = linearCombination ℤ b (linearCombination ℤ (d n) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single x m => simp [linearCombination_single, h]

/-- An equivariant solution of a boundary equation on a free orbit set. -/
theorem exists_equivariant_lift {n : ℕ} (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hfree : ∀ (g : G) (s : S (n + 1)), g • s = s → g = 1) (R : S (n + 1) → T n)
    (hR : ∀ (g : G) s, R (g • s) = g • R s) (hex : ∀ s, ∃ t, δ n t = R s) :
    ∃ f : S (n + 1) → T (n + 1), (∀ (g : G) s, f (g • s) = g • f s) ∧ ∀ s, δ n (f s) = R s :=
  exists_equivariant_section (fun s t => δ n t = R s) (fun g s t h => by rw [hδ, h, hR])
    fun s => (hex s).imp fun t ht => ⟨ht, fun g hg => by rw [hfree g s hg, one_smul]⟩

/-- Existence of an equivariant chain map extending a given map in degree zero. -/
theorem exists_chainMap (hd : ∀ n (g : G) s, d n (g • s) = mapDomain (g • ·) (d n s))
    (hdd : ∀ n s, linearCombination ℤ (d n) (d (n + 1) s) = 0)
    (hfree : ∀ n (g : G) (s : S (n + 1)), g • s = s → g = 1)
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t)
    (hexact₀ : ∀ t, ε t = 0 → ∃ u, δ 0 u = t)
    (f₀ : S 0 → T 0) (hf₀ : ∀ (g : G) s, f₀ (g • s) = g • f₀ s)
    (hε : ∀ s, ε (linearCombination ℤ f₀ (d 0 s)) = 0) :
    ∃ f : ∀ n, S n → T n, IsChainMap (G := G) d δ f ∧ f 0 = f₀ := by
  have hR : ∀ n (a : S n → T n), (∀ (g : G) s, a (g • s) = g • a s) → ∀ (g : G) s,
      linearCombination ℤ a (d n (g • s)) = g • linearCombination ℤ a (d n s) :=
    fun n a ha g s => by rw [hd, linearCombination_mapDomain_smul a ha]
  let Good : ∀ n, (S n → T n) → Prop := fun n a =>
    (∀ (g : G) s, a (g • s) = g • a s) ∧ ∀ s, ∃ t, δ n t = linearCombination ℤ a (d n s)
  have good₀ : Good 0 f₀ := ⟨hf₀, fun s => hexact₀ _ (hε s)⟩
  have step : ∀ n (a : {a : S n → T n // Good n a}),
      ∃ b : {b : S (n + 1) → T (n + 1) // Good (n + 1) b},
        ∀ s, δ n (b.1 s) = linearCombination ℤ a.1 (d n s) := fun n a => by
    obtain ⟨b, hb, hb'⟩ := exists_equivariant_lift hδ (hfree n) _ (hR n a.1 a.2.1) a.2.2
    refine ⟨⟨b, hb, fun s => hexact n _ ?_⟩, hb'⟩
    rw [boundary_linearCombination hb', hdd, map_zero]
  choose next hnext using step
  let F : ∀ n, {a : S n → T n // Good n a} := fun n => Nat.rec ⟨f₀, good₀⟩ (fun n a => next n a) n
  exact ⟨fun n => (F n).1, ⟨fun n => (F n).2.1, fun n s => hnext n (F n) s⟩, rfl⟩

/-- Two equivariant chain maps with the same augmentation that agree on the points of degree
zero with non-trivial stabiliser are equivariantly homotopic. -/
theorem exists_homotopy (hd : ∀ n (g : G) s, d n (g • s) = mapDomain (g • ·) (d n s))
    (hdd : ∀ n s, linearCombination ℤ (d n) (d (n + 1) s) = 0)
    (hfree : ∀ n (g : G) (s : S (n + 1)), g • s = s → g = 1)
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t)
    (hexact₀ : ∀ t, ε t = 0 → ∃ u, δ 0 u = t)
    {f f' : ∀ n, S n → T n} (hf : IsChainMap (G := G) d δ f)
    (hf' : IsChainMap (G := G) d δ f') (hε : ∀ s, ε (f' 0 s) = ε (f 0 s))
    (hagree : ∀ s, f' 0 s = f 0 s ∨ ∀ g : G, g • s = s → g = 1) :
    ∃ h : ∀ n, S n → T (n + 1), (∀ n (g : G) s, h n (g • s) = g • h n s) ∧
      (∀ s, δ 0 (h 0 s) = f' 0 s - f 0 s) ∧
      ∀ n s, δ (n + 1) (h (n + 1) s) =
        f' (n + 1) s - f (n + 1) s - linearCombination ℤ (h n) (d n s) := by
  obtain ⟨h₀, hh₀, hh₀'⟩ :=
    exists_equivariant_section (G := G) (fun s t => δ 0 t = f' 0 s - f 0 s)
    (fun g s t h => by rw [hδ, h, hf.equivariant, hf'.equivariant, smul_sub]) fun s => by
      rcases hagree s with h | h
      · exact ⟨0, by rw [map_zero, h, sub_self], fun g _ => smul_zero g⟩
      · obtain ⟨t, ht⟩ := hexact₀ (f' 0 s - f 0 s) (by rw [map_sub, hε, sub_self])
        exact ⟨t, ht, fun g hg => by rw [h g hg, one_smul]⟩
  let R : ∀ n, (S n → T (n + 1)) → S (n + 1) → T (n + 1) := fun n a s =>
    f' (n + 1) s - f (n + 1) s - linearCombination ℤ a (d n s)
  let Good : ∀ n, (S n → T (n + 1)) → Prop := fun n a =>
    (∀ (g : G) s, a (g • s) = g • a s) ∧ ∀ s, δ n (R n a s) = 0
  have good₀ : Good 0 h₀ := ⟨hh₀, fun s => by
    rw [map_sub, map_sub, hf.comm, hf'.comm]
    have : ∀ z, δ 0 (linearCombination ℤ h₀ z) =
        linearCombination ℤ (f' 0) z - linearCombination ℤ (f 0) z := fun z => by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]; abel
      | single x m => simp [linearCombination_single, hh₀', smul_sub]
    rw [this, sub_self]⟩
  have step : ∀ n (a : {a : S n → T (n + 1) // Good n a}),
      ∃ b : {b : S (n + 1) → T (n + 2) // Good (n + 1) b},
        ∀ s, δ (n + 1) (b.1 s) = R n a.1 s := fun n a => by
    obtain ⟨b, hb, hb'⟩ :=
      exists_equivariant_section (G := G) (fun s t => δ (n + 1) t = R n a.1 s)
      (fun g s t h => by
        rw [hδ, h]
        simp only [R]
        rw [hd, linearCombination_mapDomain_smul a.1 a.2.1, hf.equivariant, hf'.equivariant,
          smul_sub, smul_sub])
      fun s => by
        obtain ⟨t, ht⟩ := hexact n _ (a.2.2 s)
        exact ⟨t, ht, fun g hg => by rw [hfree n g s hg, one_smul]⟩
    refine ⟨⟨b, hb, fun s => ?_⟩, hb'⟩
    have key : ∀ z, δ (n + 1) (linearCombination ℤ b z) = linearCombination ℤ (f' (n + 1)) z -
        linearCombination ℤ (f (n + 1)) z -
          linearCombination ℤ a.1 (linearCombination ℤ (d n) z) := fun z => by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]; abel
      | single x m => simp [linearCombination_single, hb', R, smul_sub]
    simp only [R]
    rw [map_sub, map_sub, hf.comm, hf'.comm, key, hdd, map_zero, sub_zero, sub_self]
  choose next hnext using step
  let H : ∀ n, {a : S n → T (n + 1) // Good n a} := fun n =>
    Nat.rec ⟨h₀, good₀⟩ (fun n a => next n a) n
  exact ⟨fun n => (H n).1, fun n => (H n).2.1, hh₀', fun n s => hnext n (H n) s⟩

/-- **Comparison.** Two equivariant chain maps that agree on the points of degree zero with
non-trivial stabiliser give the same value of an invariant map that kills boundaries, on every
chain whose boundary vanishes in the coinvariants. -/
theorem value_eq (hd : ∀ n (g : G) s, d n (g • s) = mapDomain (g • ·) (d n s))
    (hdd : ∀ n s, linearCombination ℤ (d n) (d (n + 1) s) = 0)
    (hfree : ∀ n (g : G) (s : S (n + 1)), g • s = s → g = 1)
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t)
    (hexact₀ : ∀ t, ε t = 0 → ∃ u, δ 0 u = t)
    {f f' : ∀ n, S n → T n} (hf : IsChainMap (G := G) d δ f)
    (hf' : IsChainMap (G := G) d δ f') (hε : ∀ s, ε (f' 0 s) = ε (f 0 s))
    (hagree : ∀ s, f' 0 s = f 0 s ∨ ∀ g : G, g • s = s → g = 1)
    {A : Type*} [AddCommGroup A] {n : ℕ} (V : T (n + 1) →+ A)
    (hV : ∀ (g : G) t, V (g • t) = V t) (hVδ : ∀ t, V (δ (n + 1) t) = 0)
    {c : S (n + 1) →₀ ℤ}
    (hc : mapDomain (Quotient.mk'' : S n → MulAction.orbitRel.Quotient G (S n))
      (linearCombination ℤ (d n) c) = 0) :
    V (linearCombination ℤ (f' (n + 1)) c) = V (linearCombination ℤ (f (n + 1)) c) := by
  obtain ⟨h, hh, -, hh'⟩ := exists_homotopy hd hdd hfree hδ hexact hexact₀ hf hf' hε hagree
  have key : ∀ z : S (n + 1) →₀ ℤ, V (linearCombination ℤ (f' (n + 1)) z) -
      V (linearCombination ℤ (f (n + 1)) z) =
        linearCombination ℤ (fun s => V (h n s)) (linearCombination ℤ (d n) z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, ← hx, ← hy]; abel
    | single x m =>
      have h1 : V (f' (n + 1) x) - V (f (n + 1) x) = V (linearCombination ℤ (h n) (d n x)) := by
        have := congrArg V (hh' n x)
        rw [hVδ, map_sub, map_sub] at this
        exact (sub_eq_zero.1 this.symm)
      have h2 : V (linearCombination ℤ (h n) (d n x)) =
          linearCombination ℤ (fun s => V (h n s)) (d n x) :=
        apply_linearCombination ℤ V.toIntLinearMap (h n) (d n x)
      simp only [linearCombination_single, map_smul, map_zsmul, ← smul_sub, h1, h2]
  rw [← sub_eq_zero, key]
  exact linearCombination_eq_zero_of_mapDomain_eq_zero _ (fun g s => by rw [hh, hV]) hc

end EquivariantChain
